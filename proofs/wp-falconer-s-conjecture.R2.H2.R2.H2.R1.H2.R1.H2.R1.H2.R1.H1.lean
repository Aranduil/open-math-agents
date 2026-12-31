import OMAReductions.R_wp_falconer_s_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
/-!
-- Source: https://github.com/openai/math/tree/main/lean/OAI/MeasureTheory/Falconer (Apache-2.0)
-- Credit: OpenAI; @laurilehtinen (Lean v4.33.1 proof block B04 H1: F06)
-/
section
open scoped Classical BigOperators
namespace OAI.Falconer
private theorem normalizedAmbientDescriptorJet_sphere {d : ℕ} (Q : DyadicCube d)
    (ρ : MeasureTheory.Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (b : OAI.PlanarFalconer.PolicyDescriptor) (S : Finset (Sphere d))
    (k : ℕ) (v : Fin k → Space d) (x : Space d) (w : Sphere d) :
    (normalizedAmbientDescriptorJet Q ρ m N σ J i b S k v x w : ℂ) =
      normalizedDescriptorJet Q ρ m N σ J i b S k v x w := rfl
end OAI.Falconer
variable [_c0 : FalcCut0] [_c1 : FalcCut1] [_c2 : FalcCut2] [_c3 : FalcCut3]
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
theorem center_sub_eq_grid_sub : ∀ {d n : ℕ} (Q : OAI.Falconer.DyadicCube d) (p q : List (Fin d → Bool)), p.length = n → q.length = n → (Q.descendant p).center - (Q.descendant q).center = OAI.Falconer.scaledGridPoint ((2 : ℝ) ^ n / Q.side) (OAI.Falconer.dyadicCode p) - OAI.Falconer.scaledGridPoint ((2 : ℝ) ^ n / Q.side) (OAI.Falconer.dyadicCode q) := _c0.t2
end OAI.Falconer.DyadicCube
namespace OAI.Falconer.DyadicCube
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem measurable : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), MeasurableSet Q.carrier := _c0.t3
end OAI.Falconer.DyadicCube
namespace OAI.Falconer.DyadicCube
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem parallel_count : ∀ {d n g C : ℕ} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (A : Finset (List (Fin d → Bool))), (∀ p ∈ A, p.length = n) → g ≤ n → ∀ (w₀ base : OAI.Falconer.Space d), ‖w₀‖ = (1 : ℝ) → ∀ {τ δ W : ℝ}, (0 : ℝ) ≤ δ → (2 : ℝ) * τ + (2 : ℝ) * δ * (√(↑d : ℝ) * (Q.side / (2 : ℝ) ^ g)) ≤ W → (∀ a ∈ A, ∃ (w : OAI.Falconer.Space d), ‖w‖ = (1 : ℝ) ∧ ‖w - w₀‖ ≤ δ ∧ {z ∈ A | List.take g z = List.take g a ∧ ‖(Q.descendant z).center - (Q.descendant a).center‖ ≤ √(↑d : ℝ) * (Q.side / (2 : ℝ) ^ g) ∧ ‖OAI.Falconer.perpendicularPart w ((Q.descendant z).center - (Q.descendant a).center)‖ ≤ W}.card ≤ C) → {z ∈ A | ‖OAI.Falconer.perpendicularPart w₀ ((Q.descendant z).center - base)‖ ≤ τ}.card ≤ C * (2 : ℕ) ^ (d * g) := _c0.t4
end OAI.Falconer.DyadicCube
namespace OAI.Falconer.DyadicCube
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem restrict_occupiedPaths : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) (n : ℕ), μ.restrict Q.carrier = ∑ p ∈ Q.occupiedPaths μ n, μ.restrict (Q.descendant p).carrier := _c0.t5
end OAI.Falconer.DyadicCube
namespace OAI.Falconer.Regularization
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem class_mass_sum : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) {N : ℕ} {L : Finset (OAI.Falconer.Regularization.CellPath d)}, L ⊆ OAI.Falconer.cubePaths d N → ∀ (f : OAI.Falconer.Regularization.CellPath d → List ℕ), ∑ T ∈ Finset.image f L, (OAI.Falconer.Regularization.classMeasure Q μ L f T : Set (OAI.Falconer.Space d) → ENNReal) Set.univ = (μ : Set (OAI.Falconer.Space d) → ENNReal) (OAI.Falconer.Regularization.leafUnion Q L) := _c0.t31
end OAI.Falconer.Regularization
namespace OAI.Falconer.Regularization
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem regularizationSet_measurable : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) (N B : ℕ) (T : List ℕ), MeasurableSet (OAI.Falconer.Regularization.regularizationSet Q μ N B T) := _c0.t45
end OAI.Falconer.Regularization
namespace OAI.Falconer.Regularization
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem regularization_class_probability : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsProbabilityMeasure μ] (N B : ℕ) {p : OAI.Falconer.Regularization.CellPath d}, p ∈ OAI.Falconer.Regularization.regularizationLeaves Q μ N → MeasureTheory.IsProbabilityMeasure (OAI.Falconer.Regularization.normalizedClass Q μ (OAI.Falconer.Regularization.regularizationLeaves Q μ N) (OAI.Falconer.Regularization.regularizationLabel Q μ N B) (OAI.Falconer.Regularization.regularizationLabel Q μ N B p)) := _c0.t46
end OAI.Falconer.Regularization
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem grid_ball_card : ∀ {d L : ℕ} {s r : ℝ}, (0 : ℝ) < s → r * s ≤ (↑L : ℝ) → ∀ (S : Finset (Fin d → ℤ)) (w : Fin d → ℤ), (∀ z ∈ S, ‖OAI.Falconer.scaledGridPoint s z - OAI.Falconer.scaledGridPoint s w‖ ≤ r) → S.card ≤ ((2 : ℕ) * L + (1 : ℕ)) ^ d := _c0.t83
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem independentAngularEnergy_graph_schur : ∀ {d : ℕ} {ι : Type 0} {κ : Type 0} (a v : ℝ) (Ψ : ℝ → ℝ) [MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ)] (S : Finset ι) (K : Finset κ) (G : κ → ι → ι → Prop) (U V : ι → ℝ × (↑(OAI.Falconer.Sphere d) : Type) → ℂ), (∀ i ∈ S, Measurable (U i)) → (∀ i ∈ S, Measurable (V i)) → ∀ (C D : ι → ℝ), (∀ i ∈ S, (0 : ℝ) ≤ C i) → (∀ i ∈ S, (0 : ℝ) ≤ D i) → (∀ i ∈ S, ∀ (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)), ‖U i z‖ ≤ C i) → (∀ i ∈ S, ∀ (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)), ‖V i z‖ ≤ D i) → ∀ (weight : κ → ℝ × (↑(OAI.Falconer.Sphere d) : Type) × (↑(OAI.Falconer.Sphere d) : Type) → ℝ) (degree : ℝ), (∀ (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type) × (↑(OAI.Falconer.Sphere d) : Type)), ∀ k ∈ K, (0 : ℝ) ≤ weight k z) → (∀ (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type) × (↑(OAI.Falconer.Sphere d) : Type)), ∑ k ∈ K, weight k z = (1 : ℝ)) → (∀ k ∈ K, ∀ i ∈ S, (↑(Finset.filter (G k i) S).card : ℝ) ≤ degree) → (∀ k ∈ K, ∀ j ∈ S, (↑{i ∈ S | G k i j}.card : ℝ) ≤ degree) → (2 : ℝ) ^ ((↑d : ℝ) * (v - a)) * ‖∫ (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type) × (↑(OAI.Falconer.Sphere d) : Type)), ∑ k ∈ K, weight k z • ∑ i ∈ S, ∑ j ∈ S, if G k i j then U i (z.1, z.2.1) * V i (z.1, z.2.2) * Star.star (U j (z.1, z.2.1) * V j (z.1, z.2.2)) else (0 : ℂ) ∂(OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ).prod ((OAI.Falconer.sphereMeasure d).prod (OAI.Falconer.sphereMeasure d))‖ ≤ degree * ∑ i ∈ S, OAI.Falconer.independentAngularEnergy a v Ψ (U i) (V i) := _c0.t84
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem independentAngularEnergy_product_integral : ∀ {d : ℕ} (a v : ℝ) (Ψ : ℝ → ℝ) [MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ)] (U V : ℝ × (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable U → Measurable V → ∀ {C D : ℝ}, (0 : ℝ) ≤ C → (0 : ℝ) ≤ D → (∀ (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)), ‖U z‖ ≤ C) → (∀ (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)), ‖V z‖ ≤ D) → OAI.Falconer.independentAngularEnergy a v Ψ U V = (2 : ℝ) ^ ((↑d : ℝ) * (v - a)) * ∫ (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type) × (↑(OAI.Falconer.Sphere d) : Type)), ‖U (z.1, z.2.1) * V (z.1, z.2.2)‖ ^ (2 : ℕ) ∂(OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ).prod ((OAI.Falconer.sphereMeasure d).prod (OAI.Falconer.sphereMeasure d)) := _c0.t86
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem norm_perpendicularPart_le : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {w : E}, ‖w‖ = (1 : ℝ) → ∀ (v : E), ‖OAI.Falconer.perpendicularPart w v‖ ≤ ‖v‖ := _c0.t97
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem perpendicularPart_neg : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] (w v : E), OAI.Falconer.perpendicularPart w (-v) = -OAI.Falconer.perpendicularPart w v := _c0.t103
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem perpendicularPart_test_error : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {w z : E}, ‖w‖ = (1 : ℝ) → ‖z‖ = (1 : ℝ) → ∀ (u v : E), ‖OAI.Falconer.perpendicularPart w u - OAI.Falconer.perpendicularPart z v‖ ≤ ‖u - v‖ + (2 : ℝ) * ‖w - z‖ * ‖v‖ := _c0.t105
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem retainedGrid_degree_min : ∀ {d L C₁ C₂ : ℕ} {s τ : ℝ}, (0 : ℝ) < s → (4 : ℝ) * τ * s ≤ (↑L : ℝ) → ∀ (A B : Finset (Fin d → ℤ)) (w₁ w₂ : OAI.Falconer.Space d), ‖w₁‖ = (1 : ℝ) → ‖w₂‖ = (1 : ℝ) → ∀ (row : (Fin d → ℤ) × (Fin d → ℤ)), {z ∈ A | ‖OAI.Falconer.perpendicularPart w₁ (OAI.Falconer.scaledGridPoint s z - OAI.Falconer.scaledGridPoint s row.1)‖ ≤ τ}.card ≤ C₁ → {z ∈ B | ‖OAI.Falconer.perpendicularPart w₂ (OAI.Falconer.scaledGridPoint s z - OAI.Falconer.scaledGridPoint s row.2)‖ ≤ τ}.card ≤ C₂ → (Finset.filter (OAI.Falconer.retainedGridEdge s w₁ w₂ τ row) (A ×ˢ B)).card ≤ ((2 : ℕ) * L + (1 : ℕ)) ^ d * Min.min C₁ C₂ := _c0.t131
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem sphereMoment_le : ∀ {d : ℕ} (U : ℝ × (↑(OAI.Falconer.Sphere d) : Type) → ℂ) {C : ℝ}, (0 : ℝ) ≤ C → (∀ (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)), ‖U z‖ ≤ C) → ∀ (r : ℝ), OAI.Falconer.sphereMoment U r ≤ C ^ (2 : ℕ) * (OAI.Falconer.sphereMeasure d).real Set.univ := _c0.t139
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem sphereMoment_nonneg : ∀ {d : ℕ} (U : ℝ × (↑(OAI.Falconer.Sphere d) : Type) → ℂ) (r : ℝ), (0 : ℝ) ≤ OAI.Falconer.sphereMoment U r := _c0.t141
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
theorem longitudinal_failure_nonstationary : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {w₁ w₂ z₁ z₂ : E}, ‖w₁‖ = (1 : ℝ) → ‖w₂‖ = (1 : ℝ) → ∀ (v₁ v₂ d₁ d₂ : E) {τ : ℝ}, τ < |Inner.inner ℝ z₁ d₁ + Inner.inner ℝ z₂ d₂| → ‖v₁ - d₁‖ + ‖w₁ - z₁‖ * ‖d₁‖ + (‖v₂ - d₂‖ + ‖w₂ - z₂‖ * ‖d₂‖) ≤ τ / (2 : ℝ) → τ / (2 : ℝ) ≤ |Inner.inner ℝ w₁ v₁ + Inner.inner ℝ w₂ v₂| := _c1.t36
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem normalizeToSphere_measurable : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)), Measurable (OAI.Falconer.normalizeToSphere w₀) := _c1.t39
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem perpendicular_failure_chart_nonstationary : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {w₀ d : E}, ‖w₀‖ = (1 : ℝ) → ∀ {τ : ℝ}, (0 : ℝ) < τ → τ < ‖OAI.Falconer.perpendicularPart w₀ d‖ → ∃ (t : E), ‖t‖ = (1 : ℝ) ∧ Inner.inner ℝ w₀ t = (0 : ℝ) ∧ ∀ (y v : E) (u : ℝ), Inner.inner ℝ w₀ y = (0 : ℝ) → ‖y + u • t‖ ≤ (1 : ℝ) → ‖v - d‖ + (4 : ℝ) * ‖y + u • t‖ * ‖d‖ ≤ τ / (2 : ℝ) → τ / (4 : ℝ) ≤ |deriv (fun (x : ℝ) => Inner.inner ℝ (OAI.Falconer.normalizedLine (w₀ + y) t x) v) u| := _c1.t49
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem sphere_integral_rotation : ∀ {d : ℕ} (e : OAI.Falconer.Space d ≃ₗᵢ[ℝ] OAI.Falconer.Space d) (f : (↑(OAI.Falconer.Sphere d) : Type) → ℂ), ∫ (w : (↑(OAI.Falconer.Sphere d) : Type)), f (OAI.Falconer.sphereMap e w) ∂OAI.Falconer.sphereMeasure d = ∫ (w : (↑(OAI.Falconer.Sphere d) : Type)), f w ∂OAI.Falconer.sphereMeasure d := _c1.t53
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem tangent_chart_nonzero : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {w h : E}, ‖w‖ = (1 : ℝ) → Inner.inner ℝ w h = (0 : ℝ) → w + h ≠ (0 : E) := _c1.t55
end OAI.Falconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem height_nonneg : ∀ (A : ℕ → ℝ) {a p : ℕ}, a ≤ p → (0 : ℝ) ≤ OAI.PlanarFalconer.height A a p := _c1.t115
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem intervalMin_attained : ∀ (A : ℕ → ℝ) {a t : ℕ}, a ≤ t → ∃ (i : ℕ), a ≤ i ∧ i ≤ t ∧ OAI.PlanarFalconer.intervalMin A a t = A i := _c1.t125
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem intervalMin_le : ∀ (A : ℕ → ℝ) {a t i : ℕ}, a ≤ i → i ≤ t → OAI.PlanarFalconer.intervalMin A a t ≤ A i := _c1.t126
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem policyDescriptor_origin : ∀ (A : ℕ → ℝ) {N q a t : ℕ}, (0 : ℕ) < q → ∀ {d : OAI.PlanarFalconer.PolicyDescriptor}, d ∈ OAI.PlanarFalconer.policyDescriptorList A N q a t → ∃ (b : ℕ) (u : ℕ), a ≤ b ∧ u ≤ t ∧ b + (100 : ℕ) * q < u ∧ OAI.PlanarFalconer.descriptorAnchor d = OAI.PlanarFalconer.policyDepth A N q b u ∧ (0 : ℕ) < OAI.PlanarFalconer.descriptorLength d ∧ b ≤ OAI.PlanarFalconer.descriptorAnchor d - OAI.PlanarFalconer.descriptorLength d ∧ OAI.PlanarFalconer.descriptorAnchor d + OAI.PlanarFalconer.descriptorLength d ≤ u := _c1.t150
end OAI.PlanarFalconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem originalRadialSphereLaw_apply : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (ν : MeasureTheory.Measure (OAI.Falconer.Space d)) (G : Set (OAI.Falconer.Space d × OAI.Falconer.Space d)) (z : OAI.Falconer.Space d) (B : Set (↑(OAI.Falconer.Sphere d) : Type)), MeasurableSet B → (OAI.Falconer.originalRadialSphereLaw w₀ ν G z : Set (↑(OAI.Falconer.Sphere d) : Type) → ENNReal) B = (ν : Set (OAI.Falconer.Space d) → ENNReal) {x : OAI.Falconer.Space d | (z, x) ∈ G ∧ OAI.Falconer.normalizeToSphere w₀ (x - z) ∈ B} := _c2.t52
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem originalRadialSphereLaw_mass_le : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (ν : MeasureTheory.Measure (OAI.Falconer.Space d)) (G : Set (OAI.Falconer.Space d × OAI.Falconer.Space d)) (z : OAI.Falconer.Space d), (OAI.Falconer.originalRadialSphereLaw w₀ ν G z : Set (↑(OAI.Falconer.Sphere d) : Type) → ENNReal) Set.univ ≤ (ν : Set (OAI.Falconer.Space d) → ENNReal) Set.univ := _c2.t54
end OAI.Falconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem complex_product_derivative_bound : ∀ {f g : ℝ → ℂ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → ∀ {A B D : ℝ}, (0 : ℝ) ≤ A → (0 : ℝ) ≤ B → (0 : ℝ) ≤ D → ∀ (m : ℕ) (x : ℝ), (∀ k ≤ m, ‖iteratedDeriv k f x‖ ≤ A * D ^ k) → (∀ k ≤ m, ‖iteratedDeriv k g x‖ ≤ B * D ^ k) → ‖iteratedDeriv m (fun (y : ℝ) => f y * g y) x‖ ≤ (2 : ℝ) ^ m * A * B * D ^ m := _c2.t132
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem sourceAngularShellMeasure_ae_nonzero : ∀ (v : ℝ) (Ψ : ℝ → ℝ), Measurable Ψ → ∀ᵐ (r : ℝ) ∂OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ, Ψ (r / (2 : ℝ) ^ v) ≠ (0 : ℝ) := _c2.t236
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem sourceAngularShellMeasure_integral : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] (v : ℝ) {Ψ : ℝ → ℝ}, Measurable Ψ → (∀ (t : ℝ), (0 : ℝ) ≤ Ψ t) → (∀ t ≤ (0 : ℝ), Ψ t = (0 : ℝ)) → ∀ (f : ℝ → E), ∫ (r : ℝ), f r ∂OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ = ((2 : ℝ) ^ v)⁻¹ • ∫ (r : ℝ), Ψ (r / (2 : ℝ) ^ v) • f r := _c2.t237
end OAI.PlanarFalconer
namespace OAI.Falconer.DyadicCube
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descendant_cap_error : ∀ {d n : ℕ} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (p q : List (Fin d → Bool)), p.length = n → q.length = n → ∀ {x x' : OAI.Falconer.Space d}, x ∈ (Q.descendant p).carrier → x' ∈ (Q.descendant q).carrier → ∀ {δ : ℝ}, (0 : ℝ) ≤ δ → ‖x - x' - ((Q.descendant p).center - (Q.descendant q).center)‖ + (8 : ℝ) * δ * ‖(Q.descendant p).center - (Q.descendant q).center‖ ≤ (2 : ℝ) * √(↑d : ℝ) * (Q.side / (2 : ℝ) ^ n) + (8 : ℝ) * δ * (√(↑d : ℝ) * Q.side) := _c3.t0
end OAI.Falconer.DyadicCube
namespace OAI.Falconer.DyadicCube
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descendant_displacement_bound : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (p q : List (Fin d → Bool)) {x x' : OAI.Falconer.Space d}, x ∈ (Q.descendant p).carrier → x' ∈ (Q.descendant q).carrier → ‖x - x'‖ ≤ √(↑d : ℝ) * Q.side := _c3.t1
end OAI.Falconer.DyadicCube
namespace OAI.Falconer.DyadicCube
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem endpointTransform_split : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] (n : ℕ) (Ma Mp : ℝ), Mp ≠ (0 : ℝ) → ∀ (b : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable (Function.uncurry b) → ∀ {C : ℝ}, (∀ (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖b x w‖ ≤ C) → ∀ (r : ℝ) (w : (↑(OAI.Falconer.Sphere d) : Type)), OAI.Falconer.endpointTransform (μ.restrict Q.carrier) Ma b r w = (Mp / Ma) • ∑ p ∈ Q.occupiedPaths μ n, OAI.Falconer.endpointTransform (μ.restrict (Q.descendant p).carrier) Mp b r w := _c3.t2
end OAI.Falconer.DyadicCube
namespace OAI.Falconer.Regularization
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem sourceClass_absolutelyContinuous : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) (N B : ℕ) (p : OAI.Falconer.Regularization.CellPath d), (OAI.Falconer.Regularization.sourceClass Q μ N B p).AbsolutelyContinuous μ := _c3.t5
end OAI.Falconer.Regularization
namespace OAI.Falconer.Regularization
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem sourceClass_parent : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) (N B : ℕ) (p : OAI.Falconer.Regularization.CellPath d), (OAI.Falconer.Regularization.sourceClass Q μ N B p : Set (OAI.Falconer.Space d) → ENNReal) Q.carrierᶜ = (0 : ENNReal) := _c3.t6
end OAI.Falconer.Regularization
namespace OAI.Falconer.Regularization
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem uniform_descriptor_exceptional : ∀ {d : ℕ} {σ : ℝ}, (0 : ℝ) < σ → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (Q : OAI.Falconer.DyadicCube d), Q.side = (1 : ℝ) → ∀ (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsProbabilityMeasure μ] (B : ℕ), (0 : ℕ) < B → (↑B : ℝ) ≤ σ * (↑N : ℝ) → (2 : ℝ) ^ (N / B + (2 : ℕ)) ≤ ((2 : ℝ) ^ N) ^ σ → ∀ p₀ ∈ OAI.Falconer.Regularization.regularizationLeaves Q μ N, ∀ (b : OAI.PlanarFalconer.PolicyDescriptor), OAI.Falconer.descriptorValid N b → ∀ (P : OAI.Falconer.Regularization.CellPath d), List.length P = OAI.PlanarFalconer.descriptorAnchor b → (0 : ENNReal) < (OAI.Falconer.Regularization.sourceClass Q μ N B p₀ : Set (OAI.Falconer.Space d) → ENNReal) (Q.descendant P).carrier → ∀ (ν : MeasureTheory.Measure (↑(OAI.Falconer.Sphere d) : Type)), (ν : Set (↑(OAI.Falconer.Sphere d) : Type) → ENNReal) Set.univ ≤ (1 : ENNReal) → (∀ (x : OAI.Falconer.Space d) (r : ℝ), ((2 : ℝ) ^ N) ^ (-1 : ℝ) ≤ r → r ≤ (1 : ℝ) → (ν : Set (↑(OAI.Falconer.Sphere d) : Type) → ENNReal) {w : (↑(OAI.Falconer.Sphere d) : Type) | Dist.dist (↑w : OAI.Falconer.Space d) x < r} ≤ ENNReal.ofReal (((2 : ℝ) ^ N) ^ σ * r ^ ((↑d : ℝ) / (2 : ℝ)))) → ∀ (J : ℕ), (ν : Set (↑(OAI.Falconer.Sphere d) : Type) → ENNReal) (OAI.Falconer.descriptorGoodDirections Q (OAI.Falconer.Regularization.sourceClass Q μ N B p₀) (fun (u : ℝ) => OAI.Falconer.Regularization.sourceUnitProfile Q μ N B p₀ (u / (↑N : ℝ))) N σ J (0 : ℕ) P b)ᶜ ≤ ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-σ)) := _c3.t8
end OAI.Falconer.Regularization
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem ae_occupied_anchors : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)), ∀ᵐ (x : OAI.Falconer.Space d) ∂ρ, ∀ (P : List (Fin d → Bool)), x ∈ (Q.descendant P).carrier → (0 : ENNReal) < (ρ : Set (OAI.Falconer.Space d) → ENNReal) (Q.descendant P).carrier := _c3.t9
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem ambient_symbol_chart_smooth : ∀ {n : ℕ} (e : OAI.Falconer.Space (n + (2 : ℕ)) ≃ₗᵢ[ℝ] OAI.Falconer.Space (n + (2 : ℕ))) (F : OAI.Falconer.Space (n + (2 : ℕ)) → ℂ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F → ∀ (y : OAI.Falconer.Space n), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.rotatedChartAmplitude e (fun (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) => F (↑w : OAI.Falconer.Space (n + (2 : ℕ)))) y) := _c3.t11
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem ambient_symbol_rotated_chart_budget : ∀ (n K : ℕ), ∃ (H : ℝ), (0 : ℝ) ≤ H ∧ ∀ (B : OAI.Falconer.Space (n + (2 : ℕ)) → ℂ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B → ∀ (C D : ℝ), (0 : ℝ) ≤ C → (1 : ℝ) ≤ D → (∀ j ≤ K, ∀ (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), ‖iteratedFDeriv ℝ j B (↑w : OAI.Falconer.Space (n + (2 : ℕ)))‖ ≤ C * D ^ j) → ∀ (e : OAI.Falconer.Space (n + (2 : ℕ)) ≃ₗᵢ[ℝ] OAI.Falconer.Space (n + (2 : ℕ))) (y : OAI.Falconer.Space n), ‖y‖ ≤ (1 : ℝ) → ∀ u ∈ Set.Icc (-1 : ℝ) (1 : ℝ), ∀ k ≤ K, ‖iteratedDeriv k (OAI.Falconer.rotatedChartAmplitude e (fun (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) => B (↑w : OAI.Falconer.Space (n + (2 : ℕ)))) y) u‖ ≤ H * C * D ^ k := _c3.t12
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem angular_pair_factorization : ∀ {d : ℕ} (Λ : ℝ) (v₁ v₂ : OAI.Falconer.Space d) (b₁ b₂ : (↑(OAI.Falconer.Sphere d) : Type) → ℂ), ∫ (z : (↑(OAI.Falconer.Sphere d) : Type) × (↑(OAI.Falconer.Sphere d) : Type)), Complex.exp (Complex.I * (↑Λ : ℂ) * ((↑(Inner.inner ℝ (↑z.1 : OAI.Falconer.Space d) v₁) : ℂ) + (↑(Inner.inner ℝ (↑z.2 : OAI.Falconer.Space d) v₂) : ℂ))) * b₁ z.1 * b₂ z.2 ∂(OAI.Falconer.sphereMeasure d).prod (OAI.Falconer.sphereMeasure d) = (∫ (w : (↑(OAI.Falconer.Sphere d) : Type)), OAI.Falconer.sphereOscillator Λ v₁ w * b₁ w ∂OAI.Falconer.sphereMeasure d) * ∫ (w : (↑(OAI.Falconer.Sphere d) : Type)), OAI.Falconer.sphereOscillator Λ v₂ w * b₂ w ∂OAI.Falconer.sphereMeasure d := _c3.t13
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem angular_pair_outer_bound : ∀ {d : ℕ} {X : Type 0} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ] (Λ : ℝ) (v₁ v₂ : X → OAI.Falconer.Space d) (b₁ b₂ : X → (↑(OAI.Falconer.Sphere d) : Type) → ℂ) {A B : ℝ}, (0 : ℝ) ≤ A → (∀ (x : X), ‖∫ (w : (↑(OAI.Falconer.Sphere d) : Type)), OAI.Falconer.sphereOscillator Λ (v₁ x) w * b₁ x w ∂OAI.Falconer.sphereMeasure d‖ ≤ A) → (∀ (x : X) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖b₂ x w‖ ≤ B) → ‖∫ (x : X), ∫ (z : (↑(OAI.Falconer.Sphere d) : Type) × (↑(OAI.Falconer.Sphere d) : Type)), Complex.exp (Complex.I * (↑Λ : ℂ) * ((↑(Inner.inner ℝ (↑z.1 : OAI.Falconer.Space d) (v₁ x)) : ℂ) + (↑(Inner.inner ℝ (↑z.2 : OAI.Falconer.Space d) (v₂ x)) : ℂ))) * b₁ x z.1 * b₂ x z.2 ∂(OAI.Falconer.sphereMeasure d).prod (OAI.Falconer.sphereMeasure d) ∂μ‖ ≤ A * (B * (OAI.Falconer.sphereMeasure d).real Set.univ) * μ.real Set.univ := _c3.t14
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem angular_pair_spatial_swap : ∀ {d : ℕ} {X : Type 0} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ] (Λ : ℝ) (v₁ v₂ : X → OAI.Falconer.Space d), Measurable v₁ → Measurable v₂ → ∀ (b₁ b₂ : X → (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable (Function.uncurry b₁) → Measurable (Function.uncurry b₂) → ∀ {B C : ℝ}, (0 : ℝ) ≤ B → (0 : ℝ) ≤ C → (∀ (x : X) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖b₁ x w‖ ≤ B) → (∀ (x : X) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖b₂ x w‖ ≤ C) → ∫ (z : (↑(OAI.Falconer.Sphere d) : Type) × (↑(OAI.Falconer.Sphere d) : Type)), ∫ (x : X), Complex.exp (Complex.I * (↑Λ : ℂ) * ((↑(Inner.inner ℝ (↑z.1 : OAI.Falconer.Space d) (v₁ x)) : ℂ) + (↑(Inner.inner ℝ (↑z.2 : OAI.Falconer.Space d) (v₂ x)) : ℂ))) * b₁ x z.1 * b₂ x z.2 ∂μ ∂(OAI.Falconer.sphereMeasure d).prod (OAI.Falconer.sphereMeasure d) = ∫ (x : X), (∫ (w : (↑(OAI.Falconer.Sphere d) : Type)), OAI.Falconer.sphereOscillator Λ (v₁ x) w * b₁ x w ∂OAI.Falconer.sphereMeasure d) * ∫ (w : (↑(OAI.Falconer.Sphere d) : Type)), OAI.Falconer.sphereOscillator Λ (v₂ x) w * b₂ x w ∂OAI.Falconer.sphereMeasure d ∂μ := _c3.t15
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem capPairAmplitude_cap_support : ∀ {d : ℕ} (η : (↑(OAI.Falconer.Sphere d) : Type) → ℝ) (b b' : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ) (w₀ : OAI.Falconer.Space d) (δ : ℝ), (∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), η w ≠ (0 : ℝ) → ‖(↑w : OAI.Falconer.Space d) - w₀‖ ≤ δ) → ∀ (x : OAI.Falconer.Space d × OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), OAI.Falconer.capPairAmplitude η b b' x w ≠ (0 : ℂ) → ‖(↑w : OAI.Falconer.Space d) - w₀‖ ≤ δ := _c3.t16
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem capPairAmplitude_chart_derivatives : ∀ {n : ℕ} (e : OAI.Falconer.Space (n + (2 : ℕ)) ≃ₗᵢ[ℝ] OAI.Falconer.Space (n + (2 : ℕ))) (η : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type) → ℝ) (b b' : OAI.Falconer.Space (n + (2 : ℕ)) → (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type) → ℂ) (x : OAI.Falconer.Space (n + (2 : ℕ)) × OAI.Falconer.Space (n + (2 : ℕ))) (y : OAI.Falconer.Space n) (m : ℕ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.rotatedChartAmplitude e (fun (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) => (↑(η w) : ℂ)) y) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.rotatedChartAmplitude e (b x.1) y) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.rotatedChartAmplitude e (b' x.2) y) → ∀ {H B B' D : ℝ}, (0 : ℝ) ≤ H → (0 : ℝ) ≤ B → (0 : ℝ) ≤ B' → (0 : ℝ) ≤ D → ∀ (u : ℝ), (∀ k ≤ m, ‖iteratedDeriv k (OAI.Falconer.rotatedChartAmplitude e (fun (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) => (↑(η w) : ℂ)) y) u‖ ≤ H * D ^ k) → (∀ k ≤ m, ‖iteratedDeriv k (OAI.Falconer.rotatedChartAmplitude e (b x.1) y) u‖ ≤ B * D ^ k) → (∀ k ≤ m, ‖iteratedDeriv k (OAI.Falconer.rotatedChartAmplitude e (b' x.2) y) u‖ ≤ B' * D ^ k) → ∀ k ≤ m, ‖iteratedDeriv k (OAI.Falconer.rotatedChartAmplitude e (OAI.Falconer.capPairAmplitude η b b' x) y) u‖ ≤ (4 : ℝ) ^ m * H * B * B' * D ^ k := _c3.t17
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem capPairAmplitude_chart_smooth : ∀ {n : ℕ} (e : OAI.Falconer.Space (n + (2 : ℕ)) ≃ₗᵢ[ℝ] OAI.Falconer.Space (n + (2 : ℕ))) (η : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type) → ℝ) (b b' : OAI.Falconer.Space (n + (2 : ℕ)) → (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type) → ℂ) (x : OAI.Falconer.Space (n + (2 : ℕ)) × OAI.Falconer.Space (n + (2 : ℕ))) (y : OAI.Falconer.Space n), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.rotatedChartAmplitude e (fun (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) => (↑(η w) : ℂ)) y) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.rotatedChartAmplitude e (b x.1) y) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.rotatedChartAmplitude e (b' x.2) y) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.rotatedChartAmplitude e (OAI.Falconer.capPairAmplitude η b b' x) y) := _c3.t18
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem capPairAmplitude_measurable : ∀ {d : ℕ} (η : (↑(OAI.Falconer.Sphere d) : Type) → ℝ), Measurable η → ∀ (b b' : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable (Function.uncurry b) → Measurable (Function.uncurry b') → Measurable (Function.uncurry (OAI.Falconer.capPairAmplitude η b b')) := _c3.t19
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem capPairAmplitude_norm_le : ∀ {d : ℕ} (η : (↑(OAI.Falconer.Sphere d) : Type) → ℝ) (b b' : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ) {H B B' : ℝ}, (0 : ℝ) ≤ H → (0 : ℝ) ≤ B → (∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), |η w| ≤ H) → (∀ (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖b x w‖ ≤ B) → (∀ (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖b' x w‖ ≤ B') → ∀ (x : OAI.Falconer.Space d × OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖OAI.Falconer.capPairAmplitude η b b' x w‖ ≤ H * (B * B') := _c3.t20
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorAmbientMask_tsupport_good : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : OAI.PlanarFalconer.PolicyDescriptor) (S : Finset (↑(OAI.Falconer.Sphere d) : Type)) (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), (↑w : OAI.Falconer.Space d) ∈ tsupport (OAI.Falconer.descriptorAmbientMask Q ρ m N σ J i b S x) → (x, w) ∈ OAI.Falconer.descriptorEndpointGood Q ρ m N σ J (i + (1 : ℕ)) b := _c3.t28
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorAmbientProduct_complex_global_budget : ∀ (d K : ℕ), ∃ (C : ℝ), (1 : ℝ) ≤ C ∧ ∀ (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)) (D : ℝ), (0 : ℝ) ≤ D → (∀ b ∈ B, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → (∀ b ∈ B, (OAI.Falconer.descriptorMaskRadius N σ b)⁻¹ ≤ D) → ∀ (x z : OAI.Falconer.Space d), ∀ k ≤ K, ‖iteratedFDeriv ℝ k (fun (w : OAI.Falconer.Space d) => (↑(OAI.Falconer.descriptorAmbientProduct Q ρ m N σ J i B S x w) : ℂ)) z‖ ≤ ((↑B.card : ℝ) * C * D) ^ k := _c3.t29
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorAmbientProduct_sphere : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)) (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), OAI.Falconer.descriptorAmbientProduct Q ρ m N σ J i B S x (↑w : OAI.Falconer.Space d) = OAI.Falconer.descriptorProduct Q ρ m N σ J i B S x w := _c3.t32
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorEndpointGood_measurable : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : OAI.PlanarFalconer.PolicyDescriptor), MeasurableSet (OAI.Falconer.descriptorEndpointGood Q ρ m N σ J i b) := _c3.t33
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorEndpointGood_on_cell : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : OAI.PlanarFalconer.PolicyDescriptor) (p : List (Fin d → Bool)), p.length = OAI.PlanarFalconer.descriptorAnchor b → ∀ {x : OAI.Falconer.Space d}, x ∈ (Q.descendant p).carrier → ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), (x, w) ∈ OAI.Falconer.descriptorEndpointGood Q ρ m N σ J i b ↔ w ∈ OAI.Falconer.descriptorGoodDirections Q ρ m N σ J i p b := _c3.t34
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorGoodDirections_measurable : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (P : List (Fin d → Bool)) (b : OAI.PlanarFalconer.PolicyDescriptor), MeasurableSet (OAI.Falconer.descriptorGoodDirections Q ρ m N σ J i P b) := _c3.t35
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorJetProduct_measurable : ∀ {d : ℕ} {ι : Type 0} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (F : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)) (k : ι → ℕ) (v : (j : ι) → (↑(OAI.Falconer.Sphere d) : Type) → Fin (k j) → OAI.Falconer.Space d), (∀ j ∈ F, Measurable (v j)) → Measurable (Function.uncurry (OAI.Falconer.descriptorJetProduct Q ρ m N σ J i F b S k v)) := _c3.t36
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorJetProduct_reached_split : ∀ {d : ℕ} {ι : Type 0} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (F : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)) (k : ι → ℕ) (v : (j : ι) → (↑(OAI.Falconer.Sphere d) : Type) → Fin (k j) → OAI.Falconer.Space d) (X : List (Fin d → Bool)) {x : OAI.Falconer.Space d}, x ∈ (Q.descendant X).carrier → ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), OAI.Falconer.descriptorJetProduct Q ρ m N σ J i F b S k v x w = OAI.Falconer.descriptorJetProduct Q ρ m N σ J i ({j ∈ F | OAI.PlanarFalconer.descriptorAnchor (b j) ≤ X.length}) b S k v (Q.descendant X).center w * OAI.Falconer.descriptorJetProduct Q ρ m N σ J i ({j ∈ F | X.length < OAI.PlanarFalconer.descriptorAnchor (b j)}) b S k v x w := _c3.t37
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorJetProduct_support : ∀ {d : ℕ} {ι : Type 0} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (F : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)) (k : ι → ℕ) (v : (j : ι) → (↑(OAI.Falconer.Sphere d) : Type) → Fin (k j) → OAI.Falconer.Space d) (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), OAI.Falconer.descriptorJetProduct Q ρ m N σ J i F b S k v x w ≠ (0 : ℂ) → ∀ j ∈ F, (x, w) ∈ OAI.Falconer.descriptorEndpointGood Q ρ m N σ J (i + (1 : ℕ)) (b j) := _c3.t38
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorPairTests_measurable : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor), MeasurableSet (OAI.Falconer.descriptorPairTests w₀ Q ρ m N σ J i B) := _c3.t39
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorPairTests_mono : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) {A B : Finset OAI.PlanarFalconer.PolicyDescriptor}, A ⊆ B → OAI.Falconer.descriptorPairTests w₀ Q ρ m N σ J i B ⊆ OAI.Falconer.descriptorPairTests w₀ Q ρ m N σ J i A := _c3.t40
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorProduct_bounds : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), (∀ b ∈ B, ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ∃ c ∈ S b, Dist.dist w c ≤ OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ)) → ∀ (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), (0 : ℝ) ≤ OAI.Falconer.descriptorProduct Q ρ m N σ J i B S x w ∧ OAI.Falconer.descriptorProduct Q ρ m N σ J i B S x w ≤ (1 : ℝ) := _c3.t41
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorProduct_measurable : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), Measurable (Function.uncurry (OAI.Falconer.descriptorProduct Q ρ m N σ J i B S)) := _c3.t42
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptorProduct_pair_support : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), (∀ b ∈ B, ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ∃ c ∈ S b, Dist.dist w c ≤ OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ)) → ∀ {x y : OAI.Falconer.Space d}, OAI.Falconer.descriptorProduct Q ρ m N σ J i B S x (OAI.Falconer.normalizeToSphere w₀ (x - y)) * OAI.Falconer.descriptorProduct Q ρ m N σ J i B S y (OAI.Falconer.normalizeToSphere w₀ (x - y)) ≠ (0 : ℝ) → (x, y) ∈ OAI.Falconer.descriptorPairTests w₀ Q ρ m N σ J (i + (1 : ℕ)) B := _c3.t43
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem descriptor_projection_original_bound : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i p t : ℕ) (P : List (Fin d → Bool)), ∀ w ∈ OAI.Falconer.descriptorGoodDirections Q ρ m N σ J i P (OAI.PlanarFalconer.PolicyDescriptor.projection p t), ((ρ.restrict (Q.descendant P).carrier).prod (ρ.restrict (Q.descendant P).carrier) : Set (OAI.Falconer.Space d × OAI.Falconer.Space d) → ENNReal) {z : OAI.Falconer.Space d × OAI.Falconer.Space d | |Inner.inner ℝ (↑w : OAI.Falconer.Space d) (z.1 - z.2)| ≤ OAI.Falconer.angularTestWidth N σ J i t} ≤ ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ (t - p) * ((2 : ℝ) ^ N) ^ (OAI.Falconer.Regularization.profileDrop m N ((↑d : ℝ) / (2 : ℝ)) p t + (1000 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * σ)) * (ρ : Set (OAI.Falconer.Space d) → ENNReal) (Q.descendant P).carrier ^ (2 : ℕ) := _c3.t44
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem directionalLaplacianTrace_norm_le : ∀ {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (v : Fin n → E), (∀ (i : Fin n), ‖v i‖ ≤ (1 : ℝ)) → letI : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℂ) := inferInstance; letI : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℂ) := inferInstance; ‖OAI.Falconer.directionalLaplacianTrace v‖ ≤ (↑n : ℝ) := _c3.t46
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem dyadic_suffix_error : ∀ {a p t : ℕ}, a + t ≤ (2 : ℕ) * p → ((1 : ℝ) / (2 : ℝ) ^ p) ^ (2 : ℕ) / ((1 : ℝ) / (2 : ℝ) ^ a) ≤ (1 : ℝ) / (2 : ℝ) ^ t := _c3.t47
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem endpointCapCrossTerm_four_point : ∀ {d : ℕ} (μ μ' ν ν' : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure μ'] [MeasureTheory.IsFiniteMeasure ν] [MeasureTheory.IsFiniteMeasure ν'] (M M' P P' v : ℝ) (Ψ : ℝ → ℝ) (b b' c c' : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ) (η θ : (↑(OAI.Falconer.Sphere d) : Type) → ℝ), OAI.Falconer.endpointCapCrossTerm μ μ' ν ν' M M' P P' v Ψ b b' c c' η θ = (M⁻¹ * M'⁻¹ * (P⁻¹ * P'⁻¹)) • OAI.Falconer.expandedCapTerm ((μ.prod μ').prod (ν.prod ν')) v Ψ (fun (x : (OAI.Falconer.Space d × OAI.Falconer.Space d) × OAI.Falconer.Space d × OAI.Falconer.Space d) => x.1.1 - x.1.2) (fun (x : (OAI.Falconer.Space d × OAI.Falconer.Space d) × OAI.Falconer.Space d × OAI.Falconer.Space d) => x.2.1 - x.2.2) (fun (x : (OAI.Falconer.Space d × OAI.Falconer.Space d) × OAI.Falconer.Space d × OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)) => OAI.Falconer.capPairAmplitude η b b' x.1 w) fun (x : (OAI.Falconer.Space d × OAI.Falconer.Space d) × OAI.Falconer.Space d × OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)) => OAI.Falconer.capPairAmplitude θ c c' x.2 w := _c3.t48
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem endpointTransform_angular_factor : ∀ {d : ℕ} (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (M : ℝ) (b : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ) (m : (↑(OAI.Falconer.Sphere d) : Type) → ℂ) (r : ℝ) (w : (↑(OAI.Falconer.Sphere d) : Type)), OAI.Falconer.endpointTransform ρ M (fun (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)) => m w * b x w) r w = m w * OAI.Falconer.endpointTransform ρ M b r w := _c3.t49
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem endpointTransform_mul_star : ∀ {d : ℕ} (μ ν : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν] (M P : ℝ) (b c : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ) (r : ℝ) (w : (↑(OAI.Falconer.Sphere d) : Type)), OAI.Falconer.endpointTransform μ M b r w * Star.star (OAI.Falconer.endpointTransform ν P c r w) = (M⁻¹ * P⁻¹) • ∫ (z : OAI.Falconer.Space d × OAI.Falconer.Space d), Complex.exp (Complex.I * (↑(r * Inner.inner ℝ (↑w : OAI.Falconer.Space d) (z.1 - z.2)) : ℂ)) * (b z.1 w * Star.star (c z.2 w)) ∂μ.prod ν := _c3.t50
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem endpointTransform_norm_le : ∀ {d : ℕ} (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] {M C : ℝ}, (0 : ℝ) < M → ∀ (b : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ), (∀ (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖b x w‖ ≤ C) → ∀ (r : ℝ) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖OAI.Falconer.endpointTransform ρ M b r w‖ ≤ C * ρ.real Set.univ / M := _c3.t51
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem euclidean_iterated_laplacian_derivative_bound : ∀ {n : ℕ} {f : OAI.Falconer.Space n → ℂ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ∀ (j k : ℕ) (x : OAI.Falconer.Space n), ‖iteratedFDeriv ℝ k (Laplacian.laplacian^[j] f) x‖ ≤ (↑n : ℝ) ^ j * ‖iteratedFDeriv ℝ (k + (2 : ℕ) * j) f x‖ := _c3.t52
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem exists_adapted_chart_frame : ∀ {n : ℕ} {w t : OAI.Falconer.Space (n + (2 : ℕ))}, ‖w‖ = (1 : ℝ) → ‖t‖ = (1 : ℝ) → Inner.inner ℝ w t = (0 : ℝ) → ∃ (e : OAI.Falconer.Space (n + (2 : ℕ)) ≃ₗᵢ[ℝ] OAI.Falconer.Space (n + (2 : ℕ))), (e : OAI.Falconer.Space (n + (2 : ℕ)) → OAI.Falconer.Space (n + (2 : ℕ))) (OAI.Falconer.chartPole n) = w ∧ (e : OAI.Falconer.Space (n + (2 : ℕ)) → OAI.Falconer.Space (n + (2 : ℕ))) (OAI.Falconer.chartAxis n) = t := _c3.t53
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem expandedCapTerm_radial_swap : ∀ {d : ℕ} {X : Type 0} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ] (v : ℝ) (Ψ : ℝ → ℝ) {W : ℝ}, (0 : ℝ) ≤ W → (∀ (t : ℝ), Ψ t ≤ W) → (∀ (t : ℝ), (4 : ℝ) < t → Ψ t = (0 : ℝ)) → ∀ (v₁ v₂ : X → OAI.Falconer.Space d), Measurable v₁ → Measurable v₂ → ∀ (b₁ b₂ : X → (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable (Function.uncurry b₁) → Measurable (Function.uncurry b₂) → ∀ {B₁ B₂ : ℝ}, (0 : ℝ) ≤ B₁ → (∀ (x : X) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖b₁ x w‖ ≤ B₁) → (∀ (x : X) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖b₂ x w‖ ≤ B₂) → OAI.Falconer.expandedCapTerm μ v Ψ v₁ v₂ b₁ b₂ = ∫ (p : ((↑(OAI.Falconer.Sphere d) : Type) × (↑(OAI.Falconer.Sphere d) : Type)) × X), ∫ (r : ℝ), b₁ p.2 p.1.1 * b₂ p.2 p.1.2 * Complex.exp (Complex.I * (↑(r * (Inner.inner ℝ (↑p.1.1 : OAI.Falconer.Space d) (v₁ p.2) + Inner.inner ℝ (↑p.1.2 : OAI.Falconer.Space d) (v₂ p.2))) : ℂ)) ∂OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ ∂((OAI.Falconer.sphereMeasure d).prod (OAI.Falconer.sphereMeasure d)).prod μ := _c3.t54
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem gnomonicChart_coordinateJoin : ∀ {n : ℕ} (x : OAI.Falconer.Space n) (u : ℝ), (↑(OAI.Falconer.gnomonicChart (OAI.Falconer.coordinateJoin x u)) : OAI.Falconer.Space (n + (1 : ℕ) + (1 : ℕ))) = OAI.Falconer.normalizedLine (OAI.Falconer.chartPole n + OAI.Falconer.transverseLift x) (OAI.Falconer.chartAxis n) u := _c3.t55
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem gnomonic_sphere_integral : OAI.Falconer.PublishedGnomonicSurface → ∀ {n : ℕ}, (2 : ℕ) ≤ n → ∀ (f : (↑(OAI.Falconer.Sphere (n + (1 : ℕ))) : Type) → ℂ), Measurable f → (∀ w ∉ OAI.Falconer.northHemisphere n, f w = (0 : ℂ)) → ∫ (w : (↑(OAI.Falconer.Sphere (n + (1 : ℕ))) : Type)), f w ∂OAI.Falconer.sphereMeasure (n + (1 : ℕ)) = ∫ (x : OAI.Falconer.Space n), OAI.Falconer.gnomonicDensity x • f (OAI.Falconer.gnomonicChart x) := _c3.t56
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem independentAngularEnergy_remove_factors : ∀ {d : ℕ} (a v : ℝ) (Ψ : ℝ → ℝ) [MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ)] (U V : ℝ × (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable U → Measurable V → ∀ (m n : (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable m → Measurable n → ∀ {B C D E : ℝ}, (0 : ℝ) ≤ B → (0 : ℝ) ≤ C → (0 : ℝ) ≤ D → (0 : ℝ) ≤ E → (∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖m w‖ ≤ B) → (∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖n w‖ ≤ C) → (∀ (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)), ‖U z‖ ≤ D) → (∀ (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)), ‖V z‖ ≤ E) → (OAI.Falconer.independentAngularEnergy a v Ψ (fun (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)) => m z.2 * U z) fun (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)) => n z.2 * V z) ≤ B ^ (2 : ℕ) * C ^ (2 : ℕ) * OAI.Falconer.independentAngularEnergy a v Ψ U V := _c3.t57
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem inner_isometry_pullback : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] (e : E ≃ₗᵢ[ℝ] E) (x v : E), Inner.inner ℝ ((e : E → E) x) v = Inner.inner ℝ x ((e.symm : E → E) v) := _c3.t59
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem measurable_endpointTransform : ∀ {d : ℕ} (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (M : ℝ) (b : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable (Function.uncurry b) → Measurable fun (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)) => OAI.Falconer.endpointTransform ρ M b z.1 z.2 := _c3.t61
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem normalizedAmbientDescriptorJet_contDiff : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : OAI.PlanarFalconer.PolicyDescriptor) (S : Finset (↑(OAI.Falconer.Sphere d) : Type)) (k : ℕ) (v : Fin k → OAI.Falconer.Space d) (x : OAI.Falconer.Space d), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.normalizedAmbientDescriptorJet Q ρ m N σ J i b S k v x) := _c3.t62
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem normalizedAmbientJetProduct_uniform_budget : ∀ (d K L : ℕ), ∃ (A : ℝ), (1 : ℝ) ≤ A ∧ ∀ {ι : Type 0} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (F : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)) (k : ι → ℕ) (v : (j : ι) → Fin (k j) → OAI.Falconer.Space d), (∀ j ∈ F, ∀ w ∈ S (b j), ∀ z ∈ S (b j), w ≠ z → OAI.Falconer.descriptorMaskRadius N σ (b j) / (2 : ℝ) ≤ Dist.dist w z) → ∑ j ∈ F, k j ≤ K → (∀ j ∈ F, ∀ (t : Fin (k j)), ‖v j t‖ ≤ (1 : ℝ)) → ∀ (D : ℝ), (1 : ℝ) ≤ D → (∀ j ∈ F, (OAI.Falconer.descriptorMaskRadius N σ (b j))⁻¹ ≤ D) → ∀ (x z : OAI.Falconer.Space d), ∀ t ≤ L, ‖iteratedFDeriv ℝ t (fun (w : OAI.Falconer.Space d) => ∏ j ∈ F, OAI.Falconer.normalizedAmbientDescriptorJet Q ρ m N σ J i (b j) (S (b j)) (k j) (v j) x w) z‖ ≤ A ^ K * ((↑F.card : ℝ) * A * D) ^ t := _c3.t63
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem normalizedLine_isometry : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] (e : E ≃ₗᵢ[ℝ] E) (a t : E) (u : ℝ), OAI.Falconer.normalizedLine ((e : E → E) a) ((e : E → E) t) u = (e : E → E) (OAI.Falconer.normalizedLine a t u) := _c3.t64
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem partialIteratedLaplacian_contDiffAt : ∀ {P : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace ℝ P] {n : ℕ} {F : P × OAI.Falconer.Space n → ℂ} {p : P} {x : OAI.Falconer.Space n}, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (p, x) → ∀ (j : ℕ), ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun (z : P × OAI.Falconer.Space n) => Laplacian.laplacian^[j] (fun (y : OAI.Falconer.Space n) => F (z.1, y)) z.2) (p, x) := _c3.t65
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem policy_descriptor_valid : ∀ (A : ℕ → ℝ) {N q a t : ℕ}, (0 : ℕ) < q → t ≤ N → ∀ {b : OAI.PlanarFalconer.PolicyDescriptor}, b ∈ OAI.PlanarFalconer.policyDescriptorList A N q a t → OAI.Falconer.descriptorValid N b := _c3.t67
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem quadraticJetCoefficient_contDiffAt : ∀ {P : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace ℝ P] {n : ℕ} {F : P × OAI.Falconer.Space n → ℂ} {p : P}, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (p, (0 : OAI.Falconer.Space n)) → ∀ (j : ℕ), ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun (q : P) => OAI.Falconer.quadraticJetCoefficient j fun (u : OAI.Falconer.Space n) => F (q, u)) p := _c3.t68
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem quantitative_smooth_cap_partition : ∀ (n m : ℕ), ∃ (H : ℝ), (0 : ℝ) ≤ H ∧ ∀ (δ : ℝ), (0 : ℝ) < δ → δ ≤ (1 : ℝ) → ∃ (S : Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) (η : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type) → (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type) → ℝ), (↑S.card : ℝ) ≤ ((4 : ℝ) / δ + (1 : ℝ)) ^ (n + (2 : ℕ)) ∧ (∀ (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), (↑{c ∈ S | Dist.dist w c ≤ δ}.card : ℝ) ≤ (5 : ℝ) ^ (n + (2 : ℕ))) ∧ (∀ (c : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), Measurable (η c)) ∧ (∀ (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), ∑ c ∈ S, η c w = (1 : ℝ)) ∧ (∀ c ∈ S, ∀ (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), (0 : ℝ) ≤ η c w ∧ η c w ≤ (1 : ℝ)) ∧ (∀ c ∈ S, ∀ (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), η c w ≠ (0 : ℝ) → ‖(↑w : OAI.Falconer.Space (n + (2 : ℕ))) - (↑c : OAI.Falconer.Space (n + (2 : ℕ)))‖ ≤ δ) ∧ (∀ (c : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) (e : OAI.Falconer.Space (n + (2 : ℕ)) ≃ₗᵢ[ℝ] OAI.Falconer.Space (n + (2 : ℕ))) (y : OAI.Falconer.Space n), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.rotatedChartAmplitude e (fun (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) => (↑(η c w) : ℂ)) y)) ∧ ∀ (c : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) (e : OAI.Falconer.Space (n + (2 : ℕ)) ≃ₗᵢ[ℝ] OAI.Falconer.Space (n + (2 : ℕ))) (y : OAI.Falconer.Space n), ‖y‖ ≤ (1 : ℝ) → ∀ u ∈ Set.Icc (-1 : ℝ) (1 : ℝ), ∀ k ≤ m, ‖iteratedDeriv k (OAI.Falconer.rotatedChartAmplitude e (fun (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) => (↑(η c w) : ℂ)) y) u‖ ≤ H * δ⁻¹ ^ k := _c3.t70
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem radial_discarded_term_bound_uniform : ∀ {X : Type 0} [inst : MeasurableSpace X] (φ : SchwartzMap ℝ ℂ) (Ψ : ℝ → ℝ), (∀ (u : ℝ), (φ : ℝ → ℂ) u = (↑(Ψ u) : ℂ)) → Measurable Ψ → (∀ (u : ℝ), (0 : ℝ) ≤ Ψ u) → (∀ u ≤ (0 : ℝ), Ψ u = (0 : ℝ)) → ∀ {α : ℝ}, (0 : ℝ) < α → ∀ (T : ℝ), ∃ (C : ℝ), (0 : ℝ) < C ∧ ∀ (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ] (R : ℝ), (1 : ℝ) ≤ R → ∀ (v : ℝ) (A : X → ℂ) (s : X → ℝ) (B : ℝ), (0 : ℝ) ≤ B → (∀ (x : X), ‖A x‖ ≤ B) → (∀ (x : X), A x ≠ (0 : ℂ) → (2 : ℝ) * Real.pi * R ^ α ≤ (2 : ℝ) ^ v * |s x|) → ‖∫ (x : X), ∫ (r : ℝ), A x * Complex.exp (Complex.I * (↑(r * s x) : ℂ)) ∂OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ ∂μ‖ ≤ B * C * μ.real Set.univ * R ^ (-T) := _c3.t71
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
theorem rotated_sphere_chart_nonstationary : OAI.Falconer.PublishedGnomonicSurface → ∀ (n m : ℕ), (1 : ℕ) ≤ n → ∃ (A : ℝ), (0 : ℝ) ≤ A ∧ ∀ (e : OAI.Falconer.Space (n + (2 : ℕ)) ≃ₗᵢ[ℝ] OAI.Falconer.Space (n + (2 : ℕ))) (v : OAI.Falconer.Space (n + (2 : ℕ))) (b : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type) → ℂ), Measurable b → (∀ (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), OAI.Falconer.sphereMap e.symm w ∉ OAI.Falconer.northHemisphere (n + (1 : ℕ)) → b w = (0 : ℂ)) → (∀ (y : OAI.Falconer.Space n), (1 : ℝ) < ‖y‖ → ∀ (u : ℝ), OAI.Falconer.rotatedChartAmplitude e b y u = (0 : ℂ)) → (∀ (y : OAI.Falconer.Space n), ‖y‖ ≤ (1 : ℝ) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.rotatedChartAmplitude e b y)) → (∀ (y : OAI.Falconer.Space n), ‖y‖ ≤ (1 : ℝ) → tsupport (OAI.Falconer.rotatedChartAmplitude e b y) ⊆ Set.Icc (-1 : ℝ) (1 : ℝ)) → ∀ (M C D Λ τ : ℝ), (0 : ℝ) ≤ C → (1 : ℝ) ≤ D → (0 : ℝ) < Λ → (0 : ℝ) < τ → (∀ (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), ‖b w‖ ≤ M) → ‖v‖ ≤ τ * D → (∀ (y : OAI.Falconer.Space n), ‖y‖ ≤ (1 : ℝ) → ∀ u ∈ tsupport (OAI.Falconer.rotatedChartAmplitude e b y), τ ≤ |deriv (fun (x : ℝ) => Inner.inner ℝ (OAI.Falconer.normalizedLine (OAI.Falconer.chartPole n + OAI.Falconer.transverseLift y) (OAI.Falconer.chartAxis n) x) ((e.symm : OAI.Falconer.Space (n + (2 : ℕ)) → OAI.Falconer.Space (n + (2 : ℕ))) v)) u|) → (∀ k ≤ m, ∀ (y : OAI.Falconer.Space n), ‖y‖ ≤ (1 : ℝ) → ∀ u ∈ tsupport (OAI.Falconer.rotatedChartAmplitude e b y), ‖iteratedDeriv k (OAI.Falconer.rotatedChartAmplitude e b y) u‖ ≤ C * D ^ k) → ‖∫ (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), Complex.exp (Complex.I * (↑Λ : ℂ) * (↑(Inner.inner ℝ (↑w : OAI.Falconer.Space (n + (2 : ℕ))) v) : ℂ)) * b w ∂OAI.Falconer.sphereMeasure (n + (2 : ℕ))‖ ≤ A * C * (D / (Λ * τ)) ^ m := _c3.t74
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem sphereStationaryConstant_ne_zero : ∀ (n : ℕ), OAI.Falconer.sphereStationaryConstant n ≠ (0 : ℂ) := _c3.t76
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem sphere_shared_integral_sq_le : ∀ {d : ℕ} (U V : (↑(OAI.Falconer.Sphere d) : Type) → ℂ) (ψ : (↑(OAI.Falconer.Sphere d) : Type) → ℝ), Measurable U → Measurable V → (∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), |ψ w| ≤ (1 : ℝ)) → ∀ {C D : ℝ}, (0 : ℝ) ≤ C → (0 : ℝ) ≤ D → (∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖U w‖ ≤ C) → (∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖V w‖ ≤ D) → ‖∫ (w : (↑(OAI.Falconer.Sphere d) : Type)), ψ w • (U w * Star.star (V w)) ∂OAI.Falconer.sphereMeasure d‖ ^ (2 : ℕ) ≤ (∫ (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖U w‖ ^ (2 : ℕ) ∂OAI.Falconer.sphereMeasure d) * ∫ (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖V w‖ ^ (2 : ℕ) ∂OAI.Falconer.sphereMeasure d := _c3.t77
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem uniform_descriptorEndpointGood_buffer : ∀ {d : ℕ} {σ : ℝ}, (0 : ℝ) < σ → ∀ {J : ℕ}, (0 : ℕ) < J → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (Q : OAI.Falconer.DyadicCube d), Q.side = (1 : ℝ) → ∀ (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (m : ℝ → ℝ) (b : OAI.PlanarFalconer.PolicyDescriptor), OAI.Falconer.descriptorValid N b → ∀ (i : ℕ) (x : OAI.Falconer.Space d) (w u : (↑(OAI.Falconer.Sphere d) : Type)), Dist.dist w u ≤ OAI.Falconer.angularTestRadius N σ (OAI.PlanarFalconer.descriptorLength b) → (x, w) ∈ OAI.Falconer.descriptorEndpointGood Q ρ m N σ J i b → (x, u) ∈ OAI.Falconer.descriptorEndpointGood Q ρ m N σ J (i + (1 : ℕ)) b := _c3.t80
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem uniform_descriptorProduct_core : ∀ {d : ℕ} {σ : ℝ}, (0 : ℝ) < σ → ∀ {J : ℕ}, (0 : ℕ) < J → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (Q : OAI.Falconer.DyadicCube d), Q.side = (1 : ℝ) → ∀ (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (m : ℝ → ℝ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor), (∀ b ∈ B, OAI.Falconer.descriptorValid N b) → ∀ (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), (∀ b ∈ B, ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ∃ c ∈ S b, Dist.dist w c ≤ OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ)) → ∀ (i : ℕ), ∀ x ∈ Q.carrier, ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), (∀ b ∈ B, (x, w) ∈ OAI.Falconer.descriptorEndpointGood Q ρ m N σ J i b) → OAI.Falconer.descriptorProduct Q ρ m N σ J i B S x w = (1 : ℝ) := _c3.t81
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem uniform_suffix_test_width : ∀ {σ : ℝ}, (0 : ℝ) < σ → ∀ {J : ℕ}, (0 : ℕ) < J → ∀ (C K : ℝ), (0 : ℝ) ≤ K → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (a p t : ℕ), a + t ≤ (2 : ℕ) * p → ∀ i ≤ J, C / (2 : ℝ) ^ t + K * (((1 : ℝ) / (2 : ℝ) ^ p) ^ (2 : ℕ) / ((1 : ℝ) / (2 : ℝ) ^ a)) ≤ OAI.Falconer.angularTestWidth N σ J i t := _c3.t82
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem verticalDirections_norm : ∀ {P : Type 0} [NormedAddCommGroup P] {n : ℕ} (i : Fin n), ‖OAI.Falconer.verticalDirections (P := P) n i‖ ≤ (1 : ℝ) := _c3.t83
end OAI.Falconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem angular_radial_kernel_bound : ∀ {f : ℝ → ℂ} {C S R d₁ d₂ s₁ s₂ : ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → tsupport f ⊆ Set.Icc (1 / 4 : ℝ) (4 : ℝ) → (0 : ℝ) ≤ C → (0 : ℝ) ≤ S → (0 : ℝ) ≤ R → (0 : ℝ) ≤ d₁ → (0 : ℝ) ≤ d₂ → s₁ = (1 : ℝ) ∨ s₁ = (-1 : ℝ) → s₂ = (1 : ℝ) ∨ s₂ = (-1 : ℝ) → (∀ (t : ℝ), ‖f t‖ ≤ C * S) → (∀ (t : ℝ), ‖iteratedDeriv (2 : ℕ) f t‖ ≤ C * S) → ‖OAI.PlanarFalconer.radialPhaseIntegral f (R * (s₁ * d₁ + s₂ * d₂))‖ ≤ (15 : ℝ) * C * S / ((1 : ℝ) + R * |d₁ - d₂|) ^ (2 : ℕ) := _c3.t93
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem angular_radial_product_replacement : ∀ (v : ℝ) {Ψ : ℝ → ℝ}, Measurable Ψ → (∀ (t : ℝ), (0 : ℝ) ≤ Ψ t) → (∀ (t : ℝ), Ψ t ≠ (0 : ℝ) → t ∈ Set.Ioo (1 / 4 : ℝ) (4 : ℝ)) → ∀ {W : ℝ}, (0 : ℝ) ≤ W → (∀ (t : ℝ), Ψ t ≤ W) → ∀ (A B E F : ℝ → ℂ), Measurable A → Measurable B → Measurable E → Measurable F → ∀ {C ε : ℝ}, (0 : ℝ) ≤ C → (0 : ℝ) ≤ ε → (∀ (r : ℝ), ‖A r‖ ≤ C) → (∀ (r : ℝ), ‖B r‖ ≤ C) → (∀ (r : ℝ), Ψ (r / (2 : ℝ) ^ v) ≠ (0 : ℝ) → ‖A r - E r‖ ≤ ε) → (∀ (r : ℝ), Ψ (r / (2 : ℝ) ^ v) ≠ (0 : ℝ) → ‖B r - F r‖ ≤ ε) → ‖(((2 : ℝ) ^ v)⁻¹ • ∫ (r : ℝ), Ψ (r / (2 : ℝ) ^ v) • (A r * B r)) - ((2 : ℝ) ^ v)⁻¹ • ∫ (r : ℝ), Ψ (r / (2 : ℝ) ^ v) • (E r * F r)‖ ≤ (4 : ℝ) * W * (ε * ((2 : ℝ) * C + ε)) := _c3.t94
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem binKernelConstant_ne_top : OAI.PlanarFalconer.binKernelConstant ≠ ⊤ := _c3.t95
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem binL2Norm_mul_self : ∀ (μ : MeasureTheory.Measure ℝ) (w : ℝ), OAI.PlanarFalconer.binL2Norm μ w * OAI.PlanarFalconer.binL2Norm μ w = ∑' (j : ℤ), (μ : Set ℝ → ENNReal) (OAI.PlanarFalconer.realBin w j) ^ (2 : ℕ) := _c3.t96
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem charFun_sq_integrable_finite : ∀ (μ ν : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν] (A : ℝ), MeasureTheory.Integrable (fun (r : ℝ) => ‖MeasureTheory.charFun μ (A * r)‖ ^ (2 : ℕ)) ν := _c3.t98
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem comparable_displacement_depth : ∀ {d₁ d₂ : ℝ} {a h : ℕ}, Max.max d₁ d₂ ≤ (2 : ℝ) * (2 : ℝ) ^ (-(↑a : ℝ)) → (16 : ℝ) * (2 : ℝ) ^ (-(↑h : ℝ)) < Max.max d₁ d₂ → Max.max d₁ d₂ ≤ (2 : ℝ) * d₁ → Max.max d₁ d₂ ≤ (2 : ℝ) * d₂ → ∃ (b : ℕ), a + (9 : ℕ) ≤ b ∧ b ≤ h + (5 : ℕ) ∧ ((256 : ℝ) * (2 : ℝ) ^ (-(↑b : ℝ)) < d₁ ∧ d₁ ≤ (1024 : ℝ) * (2 : ℝ) ^ (-(↑b : ℝ))) ∧ (256 : ℝ) * (2 : ℝ) ^ (-(↑b : ℝ)) < d₂ ∧ d₂ ≤ (1024 : ℝ) * (2 : ℝ) ^ (-(↑b : ℝ)) := _c3.t99
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem distance_band_kernel_bound_ennreal : ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] {A : ℝ}, (0 : ℝ) < A → ENNReal.ofReal (∫ (r : ℝ) in Set.Icc (-A) A, ‖MeasureTheory.charFun μ r‖ ^ (2 : ℕ)) ≤ ENNReal.ofReal ((32 : ℝ) * A) * ∫⁻ (z : ℝ × ℝ), ENNReal.ofReal ((1 : ℝ) / ((1 : ℝ) + A * |z.1 - z.2|) ^ (2 : ℕ)) ∂μ.prod μ := _c3.t100
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem finite_bin_collision_comparison : ∀ {ι : Type 0} (S : Finset ι) (α β : ι → MeasureTheory.Measure ℝ) [∀ (i : ι), MeasureTheory.IsFiniteMeasure (α i)] [∀ (i : ι), MeasureTheory.IsFiniteMeasure (β i)] (w : ℝ) (E : Set (ℝ × ℝ)) (F : ENNReal), (∀ i ∈ S, OAI.PlanarFalconer.binL2Norm (α i) w ^ (2 : ℕ) ≤ F * (β i : Set ℝ → ENNReal) Set.univ ^ (2 : ℕ)) → (∀ i ∈ S, ∀ j ∈ S, (∃ (k : ℤ), (α i : Set ℝ → ENNReal) (OAI.PlanarFalconer.realBin w k) ≠ (0 : ENNReal) ∧ (α j : Set ℝ → ENNReal) (OAI.PlanarFalconer.realBin w k) ≠ (0 : ENNReal)) → ((β i).prod (β j) : Set (ℝ × ℝ) → ENNReal) E = (β i : Set ℝ → ENNReal) Set.univ * (β j : Set ℝ → ENNReal) Set.univ) → OAI.PlanarFalconer.binL2Norm (∑ i ∈ S, α i) w ^ (2 : ℕ) ≤ F * ((∑ i ∈ S, β i).prod (∑ i ∈ S, β i) : Set (ℝ × ℝ) → ENNReal) E := _c3.t102
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem finite_measure_distance_collision_fourier : ∃ (C : ℝ), (0 : ℝ) < C ∧ ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] (A : ℝ), (0 : ℝ) < A → A * (μ.prod μ).real {z : ℝ × ℝ | |z.1 - z.2| ≤ (100 : ℝ) / A} ≤ C * ∫ (r : ℝ) in Set.Icc (-A) A, ‖MeasureTheory.charFun μ r‖ ^ (2 : ℕ) := _c3.t104
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem finite_measure_prod_sum : ∀ {α : Type 0} {β : Type 0} {ι : Type 0} {κ : Type 0} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β] (S : Finset ι) (T : Finset κ) (μ : ι → MeasureTheory.Measure α) (ν : κ → MeasureTheory.Measure β) [∀ (i : ι), MeasureTheory.IsFiniteMeasure (μ i)] [∀ (j : κ), MeasureTheory.IsFiniteMeasure (ν j)], (∑ i ∈ S, μ i).prod (∑ j ∈ T, ν j) = ∑ i ∈ S, ∑ j ∈ T, (μ i).prod (ν j) := _c3.t105
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem finite_measure_restrict_sum : ∀ {α : Type 0} {ι : Type 0} [inst : MeasurableSpace α] (S : Finset ι) (μ : ι → MeasureTheory.Measure α) (A : Set α), (∑ i ∈ S, μ i).restrict A = ∑ i ∈ S, (μ i).restrict A := _c3.t106
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem noncomparable_radial_frequency : ∀ {dlarge dsmall t s : ℝ}, (2 : ℝ) * dsmall ≤ dlarge → |t| ≤ dsmall → s = (1 : ℝ) ∨ s = (-1 : ℝ) → dlarge / (2 : ℝ) ≤ |s * dlarge + t| := _c3.t111
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem radialPhaseIntegral_nonzero : ∀ {f : ℝ → ℂ} {a b C xi : ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → tsupport f ⊆ Set.Icc a b → a ≤ b → xi ≠ (0 : ℝ) → ∀ (n : ℕ), (∀ (s : ℝ), ‖iteratedDeriv n f s‖ ≤ C) → ‖OAI.PlanarFalconer.radialPhaseIntegral f xi‖ ≤ C * (b - a) / |xi| ^ n := _c3.t112
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem radialStationaryProfile_contDiff : ∀ {Ψ : ℝ → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ → (∀ (t : ℝ), Ψ t ≠ (0 : ℝ) → t ∈ Set.Ioo (1 / 4 : ℝ) (4 : ℝ)) → ∀ (p : ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.PlanarFalconer.radialStationaryProfile Ψ p) := _c3.t113
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem radialStationaryProfile_derivatives : ∀ {Ψ : ℝ → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ → (∀ (t : ℝ), Ψ t ≠ (0 : ℝ) → t ∈ Set.Ioo (1 / 4 : ℝ) (4 : ℝ)) → ∀ (p : ℝ) (n : ℕ), ∃ (C : ℝ), (0 : ℝ) ≤ C ∧ ∀ j ≤ n, ∀ (s : ℝ), ‖iteratedDeriv j (OAI.PlanarFalconer.radialStationaryProfile Ψ p) s‖ ≤ C := _c3.t114
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem radialStationaryProfile_tsupport : ∀ {Ψ : ℝ → ℝ}, (∀ (t : ℝ), Ψ t ≠ (0 : ℝ) → t ∈ Set.Ioo (1 / 4 : ℝ) (4 : ℝ)) → ∀ (p : ℝ), tsupport (OAI.PlanarFalconer.radialStationaryProfile Ψ p) ⊆ Set.Icc (1 / 4 : ℝ) (4 : ℝ) := _c3.t115
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem realBin_diameter : ∀ (w : ℝ) (j : ℤ) {x y : ℝ}, x ∈ OAI.PlanarFalconer.realBin w j → y ∈ OAI.PlanarFalconer.realBin w j → |x - y| ≤ w := _c3.t116
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem realBin_measurable : ∀ (w : ℝ) (j : ℤ), MeasurableSet (OAI.PlanarFalconer.realBin w j) := _c3.t117
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem real_bin_collision_bound : ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] {w : ℝ}, (0 : ℝ) < w → ∑' (j : ℤ), (μ : Set ℝ → ENNReal) (OAI.PlanarFalconer.realBin w j) ^ (2 : ℕ) ≤ (μ.prod μ : Set (ℝ × ℝ) → ENNReal) {z : ℝ × ℝ | |z.1 - z.2| ≤ w} := _c3.t118
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem real_bin_decaying_kernel_bound : ∀ (μ ν : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν] {w : ℝ}, (0 : ℝ) < w → ∫⁻ (z : ℝ × ℝ), ENNReal.ofReal ((1 : ℝ) / ((1 : ℝ) + |z.1 - z.2| / w) ^ (2 : ℕ)) ∂μ.prod ν ≤ OAI.PlanarFalconer.binKernelConstant * (OAI.PlanarFalconer.binL2Norm μ w * OAI.PlanarFalconer.binL2Norm ν w) := _c3.t119
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem real_bin_decaying_self_kernel_bound : ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] {w : ℝ}, (0 : ℝ) < w → ∫⁻ (z : ℝ × ℝ), ENNReal.ofReal ((1 : ℝ) / ((1 : ℝ) + |z.1 - z.2| / w) ^ (2 : ℕ)) ∂μ.prod μ ≤ OAI.PlanarFalconer.binKernelConstant * (μ.prod μ : Set (ℝ × ℝ) → ENNReal) {z : ℝ × ℝ | |z.1 - z.2| ≤ w} := _c3.t120
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem real_bin_shifted_band_bound : ∀ (μ ν : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν] {w : ℝ}, (0 : ℝ) < w → ∀ (C s₀ : ℝ), (μ.prod ν : Set (ℝ × ℝ) → ENNReal) {z : ℝ × ℝ | |z.1 - z.2 - s₀| ≤ C * w} ≤ (↑(OAI.PlanarFalconer.bandOffsets C).card : ENNReal) * (OAI.PlanarFalconer.binL2Norm μ w * OAI.PlanarFalconer.binL2Norm ν w) := _c3.t121
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem real_bin_shifted_self_band_bound : ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] {w : ℝ}, (0 : ℝ) < w → ∀ (C s₀ : ℝ), (μ.prod μ : Set (ℝ × ℝ) → ENNReal) {z : ℝ × ℝ | |z.1 - z.2 - s₀| ≤ C * w} ≤ (↑(OAI.PlanarFalconer.bandOffsets C).card : ENNReal) * (μ.prod μ : Set (ℝ × ℝ) → ENNReal) {z : ℝ × ℝ | |z.1 - z.2| ≤ w} := _c3.t122
end OAI.PlanarFalconer
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem cellSymbol_measurable {d : ℕ} (Q : DyadicCube d)
    (b : Space d → Sphere d → ℂ) (hb : Measurable (Function.uncurry b)) :
    Measurable (Function.uncurry (cellSymbol Q b)) := by
  exact hb.ite (Q.measurable.preimage measurable_fst) measurable_const
theorem cellSymbol_active {d : ℕ} (Q : DyadicCube d)
    (b : Space d → Sphere d → ℂ) {x : Space d} {w : Sphere d}
    (h : cellSymbol Q b x w ≠ 0) : x ∈ Q.carrier := by
  by_contra hn
  exact h (by simp [cellSymbol,hn])
theorem cellSymbol_bound {d : ℕ} (Q : DyadicCube d)
    (b : Space d → Sphere d → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x w, ‖b x w‖ ≤ B) (x : Space d) (w : Sphere d) :
    ‖cellSymbol Q b x w‖ ≤ B := by
  by_cases hx : x ∈ Q.carrier
  · simpa [cellSymbol,hx] using hb x w
  · simpa [cellSymbol,hx] using hB
theorem endpointTransform_cellSymbol {d : ℕ} (Q : DyadicCube d)
    (μ : Measure (Space d)) (M : ℝ) (b : Space d → Sphere d → ℂ)
    (r : ℝ) (w : Sphere d) :
    endpointTransform (μ.restrict Q.carrier) M (cellSymbol Q b) r w =
      endpointTransform (μ.restrict Q.carrier) M b r w := by
  unfold endpointTransform
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem Q.measurable] with x hx
  simp [cellSymbol,hx]
theorem cellSymbol_chart_smooth {n : ℕ} (Q : DyadicCube (n+2))
    (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2))
    (b : Space (n+2) → Sphere (n+2) → ℂ) (x : Space (n+2)) (y : Space n)
    (hb : x ∈ Q.carrier → ContDiff ℝ ∞ (rotatedChartAmplitude e (b x) y)) :
    ContDiff ℝ ∞ (rotatedChartAmplitude e (cellSymbol Q b x) y) := by
  by_cases hx : x ∈ Q.carrier
  · have he : cellSymbol Q b x = b x := by funext w; simp [cellSymbol,hx]
    rw [he]
    exact hb hx
  · have he : cellSymbol Q b x = fun _ => 0 := by funext w; simp [cellSymbol,hx]
    rw [he]
    exact contDiff_const
theorem capPair_cell_active {d : ℕ} (Q Q' : DyadicCube d) (η : Sphere d → ℝ)
    (b b' : Space d → Sphere d → ℂ) {x : Space d × Space d} {w : Sphere d}
    (h : capPairAmplitude η (cellSymbol Q b) (cellSymbol Q' b') x w ≠ 0) :
    x.1 ∈ Q.carrier ∧ x.2 ∈ Q'.carrier := by
  have hpair := (mul_ne_zero_iff.mp h).2
  exact ⟨cellSymbol_active Q b (mul_ne_zero_iff.mp hpair).1,
    cellSymbol_active Q' b' (by simpa only [star_ne_zero] using (mul_ne_zero_iff.mp hpair).2)⟩
theorem cellCapPair_displacement_bounds {d n : ℕ}
    (Q : DyadicCube d) (hQ : 0 < Q.side) (p q : List (Fin d → Bool))
    (hp : p.length = n) (hq : q.length = n)
    (η : Sphere d → ℝ) (b b' : Space d → Sphere d → ℂ)
    (x : Space d × Space d) {δ : ℝ} (hδ : 0 ≤ δ)
    (hactive : ∃ w, capPairAmplitude η (cellSymbol (Q.descendant p) b)
      (cellSymbol (Q.descendant q) b') x w ≠ 0) :
    ‖x.1-x.2‖ ≤ Real.sqrt d*Q.side ∧
    ‖(x.1-x.2)-((Q.descendant p).center-(Q.descendant q).center)‖ +
      8*δ*‖(Q.descendant p).center-(Q.descendant q).center‖ ≤
        2*Real.sqrt d*(Q.side/(2 : ℝ)^n)+8*δ*(Real.sqrt d*Q.side) := by
  obtain ⟨w,hw⟩ := hactive
  obtain ⟨hx,hx'⟩ := capPair_cell_active _ _ η b b' hw
  exact ⟨Q.descendant_displacement_bound hQ p q hx hx',
    Q.descendant_cap_error hQ p q hp hq hx hx' hδ⟩
theorem endpointCapCrossTerm_cellSymbols {d : ℕ}
    (Q Q' S S' : DyadicCube d) (μ μ' ν ν' : Measure (Space d))
    (M M' P P' v : ℝ) (Ψ : ℝ → ℝ)
    (b b' c c' : Space d → Sphere d → ℂ) (η θ : Sphere d → ℝ) :
    endpointCapCrossTerm (μ.restrict Q.carrier) (μ'.restrict Q'.carrier)
      (ν.restrict S.carrier) (ν'.restrict S'.carrier) M M' P P' v Ψ b b' c c' η θ =
    endpointCapCrossTerm (μ.restrict Q.carrier) (μ'.restrict Q'.carrier)
      (ν.restrict S.carrier) (ν'.restrict S'.carrier) M M' P P' v Ψ
      (cellSymbol Q b) (cellSymbol Q' b') (cellSymbol S c) (cellSymbol S' c') η θ := by
  unfold endpointCapCrossTerm
  simp_rw [endpointTransform_cellSymbol]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem ChartSymbolControl.cell {n m : ℕ}
    {b : Space (n+2) → Sphere (n+2) → ℂ} {B D : ℝ}
    (h : ChartSymbolControl m b B D) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (Q : DyadicCube (n+2)) : ChartSymbolControl m (cellSymbol Q b) B D := by
  classical
  refine ⟨cellSymbol_measurable Q b h.measurable,
    cellSymbol_bound Q b hB h.bound,?_,?_⟩
  · intro x e y
    exact cellSymbol_chart_smooth Q e b x y (fun _ => h.smooth x e y)
  · intro e k hk x y hy u hu
    by_cases hx : x ∈ Q.carrier
    · have he : cellSymbol Q b x = b x := by funext w; simp [cellSymbol,hx]
      rw [he]
      exact h.derivative e k hk x y hy u hu
    · have he : cellSymbol Q b x = fun _ => 0 := by funext w; simp [cellSymbol,hx]
      rw [he]
      have hzero : rotatedChartAmplitude e (fun _ => (0 : ℂ)) y = fun _ => 0 := rfl
      rw [hzero]
      simp only [iteratedDeriv_const,ite_self,norm_zero]
      exact mul_nonneg hB (pow_nonneg hD k)
theorem exists_controlled_cap_partition (n m : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ (S : Finset (Sphere (n+2))) (η : Sphere (n+2) → Sphere (n+2) → ℝ),
        (S.card : ℝ) ≤ (4/δ+1)^(n+2) ∧
        (∀ w, ∑ c ∈ S, η c w = 1) ∧
        (∀ c ∈ S, ∀ w, 0 ≤ η c w) ∧
        ∀ c ∈ S, ChartCapControl m (η c) (c : Space (n+2)) δ H := by
  obtain ⟨H,hH,hmain⟩ := quantitative_smooth_cap_partition n m
  refine ⟨H,hH,?_⟩
  intro δ hδ hδ1
  obtain ⟨S,η,hcard,_hoverlap,hmeas,hpart,hbound,hsupp,hsmooth,hder⟩ := hmain δ hδ hδ1
  refine ⟨S,η,hcard,hpart,(fun c hc w => (hbound c hc w).1),?_⟩
  intro c hc
  refine ⟨hmeas c,?_,hsupp c hc,hsmooth c,?_⟩
  · intro w
    rw [abs_of_nonneg (hbound c hc w).1]
    exact (hbound c hc w).2
  · intro e k hk y hy u hu
    exact hder c e y hy u hu k hk
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
 theorem descriptorJetProduct_chartControl (n K L : ℕ) :
    ∃ A C : ℝ, 1 ≤ A ∧ 1 ≤ C ∧
      ∀ {ι : Type} (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2)))
        (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (F : Finset ι)
        (b : ι → PlanarFalconer.PolicyDescriptor)
        (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere (n+2)))
        (k : ι → ℕ) (v : (j : ι) → Fin (k j) → Space (n+2)),
      (∀ j ∈ F, ∀ w ∈ S (b j), ∀ z ∈ S (b j), w ≠ z →
        descriptorMaskRadius N σ (b j)/2 ≤ dist w z) →
      (∑ j ∈ F, k j) ≤ K → (∀ j ∈ F, ∀ t, ‖v j t‖ ≤ 1) →
      ∀ D E : ℝ, 1 ≤ D → 1 ≤ E →
      (∀ j ∈ F, (descriptorMaskRadius N σ (b j))⁻¹ ≤ D) →
      (F.card:ℝ)*A*D ≤ E →
      ChartSymbolControl L
        (descriptorJetProduct Q ρ m N σ J i F b S k (fun j _ => v j)) (C*A^K) E := by
  classical
  obtain ⟨A,hA,hAb⟩ := normalizedAmbientJetProduct_uniform_budget (n+2) K L
  obtain ⟨H,hH,hHb⟩ := ambient_symbol_rotated_chart_budget n L
  refine ⟨A,H+1,hA,by linarith,?_⟩
  intro ι Q ρ m N σ J i F b S k v hsep horder hv D E hD hE hscale hDE
  let B : Space (n+2) → Space (n+2) → ℝ := fun x z =>
    ∏ j ∈ F, normalizedAmbientDescriptorJet Q ρ m N σ J i (b j) (S (b j)) (k j) (v j) x z
  let Z : Space (n+2) → Space (n+2) → ℂ := fun x z => (B x z : ℂ)
  have hB (x : Space (n+2)) : ContDiff ℝ ∞ (B x) :=
    contDiff_prod (fun j _ => normalizedAmbientDescriptorJet_contDiff
      Q ρ m N σ J i (b j) (S (b j)) (k j) (v j) x)
  have hZ (x : Space (n+2)) : ContDiff ℝ ∞ (Z x) :=
    Complex.ofRealCLM.contDiff.comp (hB x)
  have he : descriptorJetProduct Q ρ m N σ J i F b S k (fun j _ => v j) =
      fun x (w : Sphere (n+2)) => Z x w := by
    funext x w
    simp only [descriptorJetProduct,Z,B,Complex.ofReal_prod,normalizedAmbientDescriptorJet_sphere]
  have hm := descriptorJetProduct_measurable Q ρ m N σ J i F b S k
    (fun j _ => v j) (fun _ _ => measurable_const)
  rw [he] at hm ⊢
  have hAK : 0 ≤ A^K := pow_nonneg (zero_le_one.trans hA) _
  have hjet (x : Space (n+2)) (t : ℕ) (ht : t ≤ L) (w : Sphere (n+2)) :
      ‖iteratedFDeriv ℝ t (Z x) w‖ ≤ A^K*E^t := by
    have hn := Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      ((hB x).contDiffAt (x := (w : Space (n+2)))) (WithTop.coe_le_coe.mpr le_top : (t : ℕ∞ω) ≤ ∞)
    change ‖iteratedFDeriv ℝ t (Complex.ofRealLI ∘ B x) w‖ ≤ _
    rw [hn]
    exact (hAb Q ρ m N σ J i F b S k v hsep horder hv D hD hscale x w t ht).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hDE t) hAK)
  refine ⟨hm,?_,?_,?_⟩
  · intro x w
    have h := hjet x 0 (Nat.zero_le _) w
    simp only [norm_iteratedFDeriv_zero,pow_zero,mul_one] at h
    exact h.trans (le_mul_of_one_le_left hAK (by linarith))
  · intro x e y
    exact (hZ x).comp (rotatedChartCurve_contDiff e y)
  · intro e t ht x y hy u hu
    have h := hHb (Z x) (hZ x) (A^K) E hAK hE (hjet x) e y hy u hu t ht
    exact h.trans (by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show H ≤ H+1 by linarith) hAK)
        (pow_nonneg (zero_le_one.trans hE) t)
      simpa only [mul_assoc] using this)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory Set
theorem independentAngularEnergy_bound {d : ℕ} (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (U V : ℝ × Sphere d → ℂ) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbU : ∀ z, ‖U z‖ ≤ C) (hbV : ∀ z, ‖V z‖ ≤ D) :
    independentAngularEnergy a v Ψ U V ≤
      (2:ℝ)^((d:ℝ)*(v-a)) * (C^2*D^2*(sphereMeasure d).real univ^2) *
        (PlanarFalconer.sourceAngularShellMeasure v Ψ).real univ := by
  have hb : ∀ r, ‖sphereMoment U r*sphereMoment V r‖ ≤
      C^2*D^2*(sphereMeasure d).real univ^2 := by
    intro r
    rw [Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (sphereMoment_nonneg U r) (sphereMoment_nonneg V r))]
    calc
      _ ≤ (C^2*(sphereMeasure d).real univ)*(D^2*(sphereMeasure d).real univ) :=
        mul_le_mul (sphereMoment_le U hC hbU r) (sphereMoment_le V hD hbV r)
          (sphereMoment_nonneg V r) (by positivity)
      _ = _ := by ring
  unfold independentAngularEnergy
  have hnorm := norm_integral_le_of_norm_le_const
    (μ := PlanarFalconer.sourceAngularShellMeasure v Ψ) (Filter.Eventually.of_forall hb)
  have hn : 0 ≤ ∫ r, sphereMoment U r*sphereMoment V r
      ∂PlanarFalconer.sourceAngularShellMeasure v Ψ :=
    integral_nonneg (fun r => mul_nonneg (sphereMoment_nonneg U r) (sphereMoment_nonneg V r))
  rw [Real.norm_eq_abs,abs_of_nonneg hn] at hnorm
  exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq (by ring)
theorem endpoint_angular_terminal {d : ℕ} (a v : ℝ) (Ψ : ℝ → ℝ)
    {W B ℓ R : ℝ} (hW : 0 ≤ W) (hΨW : ∀ t, Ψ t ≤ W)
    (hΨsupport : ∀ t, 4 < t → Ψ t = 0) (hB : 0 ≤ B) (hR : 0 < R)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hm₁ : μ.real univ/M₁ ≤ R^ℓ) (hm₂ : ν.real univ/M₂ ≤ R^ℓ)
    (b c : Space d → Sphere d → ℂ)
    (hb : ∀ x w, ‖b x w‖ ≤ B) (hc : ∀ x w, ‖c x w‖ ≤ B) :
    independentAngularEnergy a v Ψ
      (fun z => endpointTransform μ M₁ b z.1 z.2)
      (fun z => endpointTransform ν M₂ c z.1 z.2) ≤
    (4*W*B^4*(sphereMeasure d).real univ^2)*
      (2:ℝ)^((d:ℝ)*(v-a))*R^(4*ℓ) := by
  let := PlanarFalconer.sourceAngularShellMeasure_finite v Ψ hW hΨW hΨsupport
  have hbound₁ (z : ℝ × Sphere d) : ‖endpointTransform μ M₁ b z.1 z.2‖ ≤ B*R^ℓ := by
    exact (endpointTransform_norm_le μ hM₁ b hb z.1 z.2).trans
      (by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hm₁ hB)
  have hbound₂ (z : ℝ × Sphere d) : ‖endpointTransform ν M₂ c z.1 z.2‖ ≤ B*R^ℓ := by
    exact (endpointTransform_norm_le ν hM₂ c hc z.1 z.2).trans
      (by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hm₂ hB)
  have h := independentAngularEnergy_bound a v Ψ _ _
    (mul_nonneg hB (Real.rpow_nonneg hR.le _))
    (mul_nonneg hB (Real.rpow_nonneg hR.le _)) hbound₁ hbound₂
  apply h.trans
  calc
    _ ≤ (2:ℝ)^((d:ℝ)*(v-a)) *
        ((B*R^ℓ)^2*(B*R^ℓ)^2*(sphereMeasure d).real univ^2)*(4*W) :=
      mul_le_mul_of_nonneg_left
        (PlanarFalconer.sourceAngularShellMeasure_real_mass_le v Ψ hW hΨW hΨsupport)
        (by positivity)
    _ = _ := by
      have hr : (R^ℓ)^4 = R^(4*ℓ) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul hR.le]
        congr 1
        ring
      calc
        _ = (4*W*B^4*(sphereMeasure d).real univ^2)*
            (2:ℝ)^((d:ℝ)*(v-a))*(R^ℓ)^4 := by ring
        _ = _ := by rw [hr]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric Filter
open scoped ContDiff Topology SchwartzMap
variable {d : ℕ}
theorem spatialAnnulusKernel_eq (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) {z : Space d} (hz₁ : δ ≤ ‖z‖) (hz₂ : ‖z‖ ≤ L) :
    spatialAnnulusKernel (d := d) δ L hδ hL j z = ↑((‖z‖^j)⁻¹) := by
  have hi : spatialInnerBump (d := d) δ hδ z = 0 :=
    (spatialInnerBump (d := d) δ hδ).zero_of_le_dist (by simpa [spatialInnerBump] using hz₁)
  have ho : spatialOuterBump (d := d) L hL z = 1 :=
    (spatialOuterBump (d := d) L hL).one_of_mem_closedBall (by simpa [spatialOuterBump] using hz₂)
  simp [spatialAnnulusKernel, hi, ho]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate
variable {d : ℕ}
theorem spatialFourierPhase_sub (s : ℝ) (ξ x y : Space d) :
    spatialFourierPhase s ξ x * conj (spatialFourierPhase s ξ y) =
      Complex.exp (↑(2*Real.pi*inner ℝ ξ (s⁻¹ • (x-y)))*Complex.I) := by
  simp only [spatialFourierPhase, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add, smul_sub,
    inner_sub_right, mul_sub, Complex.ofReal_sub]
  congr 1
  ring
theorem spatialFourierCoeff_integrable (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : Integrable (spatialFourierCoeff (d := d) δ L hδ hL j) :=
  (spatialFourierCoeff (d := d) δ L hδ hL j).integrable
theorem spatialFourierSeparation (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) (s : ℝ) (x y : Space d) :
    (∫ ξ, spatialFourierCoeff (d := d) δ L hδ hL j ξ *
      (spatialFourierPhase s ξ x * conj (spatialFourierPhase s ξ y))) =
      spatialAnnulusKernel (d := d) δ L hδ hL j (s⁻¹ • (x-y)) := by
  have he := congrArg (fun f : 𝓢(Space d, ℂ) => f (s⁻¹ • (x-y)))
    (show (𝓕⁻ (𝓕 (spatialAnnulusSchwartz (d := d) δ L hδ hL j) : 𝓢(Space d, ℂ)) :
      𝓢(Space d, ℂ)) = spatialAnnulusSchwartz (d := d) δ L hδ hL j from
      FourierTransform.fourierInv_fourier_eq _)
  simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', smul_eq_mul] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with ξ
  rw [spatialFourierPhase_sub]
  exact mul_comm _ _
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory Filter
open scoped ComplexConjugate
variable {d : ℕ}
theorem spatialPairPhase_continuous (s : ℝ) :
    Continuous (fun p : Space d × (Space d × Space d) => spatialPairPhase s p.1 p.2) := by
  unfold spatialPairPhase spatialFourierPhase
  fun_prop
theorem spatialPairPhase_norm (s : ℝ) (ξ : Space d) (z : Space d × Space d) :
    ‖spatialPairPhase s ξ z‖ = 1 := by
  simp [spatialPairPhase, spatialFourierPhase_norm]
theorem spatialFourier_joint_integrable (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) (s : ℝ) (μ : Measure (Space d × Space d)) [IsFiniteMeasure μ]
    (A : Space d × Space d → ℂ) (hA : Measurable A) {C : ℝ}
    (hb : ∀ z, ‖A z‖ ≤ C) :
    Integrable (fun p : Space d × (Space d × Space d) =>
      spatialFourierCoeff (d := d) δ L hδ hL j p.1 * (spatialPairPhase s p.1 p.2 * A p.2))
      (volume.prod μ) := by
  have hm : AEStronglyMeasurable (fun p : Space d × (Space d × Space d) =>
      spatialFourierCoeff (d := d) δ L hδ hL j p.1 * (spatialPairPhase s p.1 p.2 * A p.2))
      (volume.prod μ) :=
    (spatialFourierCoeff (d := d) δ L hδ hL j).continuous.aestronglyMeasurable.comp_fst.mul
      ((spatialPairPhase_continuous s).aestronglyMeasurable.mul
        hA.aestronglyMeasurable.comp_snd)
  apply (((spatialFourierCoeff_integrable δ L hδ hL j).norm.comp_fst μ).mul_const C).mono' hm
  filter_upwards with p
  simp only [norm_mul, spatialPairPhase_norm, one_mul]
  exact mul_le_mul_of_nonneg_left (hb p.2) (norm_nonneg _)
theorem spatialFourier_integral_swap (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) (s : ℝ) (μ : Measure (Space d × Space d)) [IsFiniteMeasure μ]
    (A : Space d × Space d → ℂ) (hA : Measurable A) {C : ℝ}
    (hb : ∀ z, ‖A z‖ ≤ C) :
    (∫ z, spatialAnnulusKernel (d := d) δ L hδ hL j (s⁻¹ • (z.1-z.2)) * A z ∂μ) =
      ∫ ξ, spatialFourierCoeff (d := d) δ L hδ hL j ξ *
        ∫ z, spatialPairPhase s ξ z * A z ∂μ := by
  have he (z : Space d × Space d) :
      spatialAnnulusKernel (d := d) δ L hδ hL j (s⁻¹ • (z.1-z.2)) * A z =
        ∫ ξ, spatialFourierCoeff (d := d) δ L hδ hL j ξ * (spatialPairPhase s ξ z * A z) := by
    rw [← spatialFourierSeparation, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with ξ
    dsimp [spatialPairPhase]
    ring
  simp_rw [he]
  simpa only [integral_const_mul] using
    (integral_integral_swap (f := fun ξ z => spatialFourierCoeff (d := d) δ L hδ hL j ξ *
      (spatialPairPhase s ξ z * A z))
      (spatialFourier_joint_integrable δ L hδ hL j s μ A hA hb)).symm
theorem spatialInverseDistance_integral_separation
    (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) (j : ℕ) {s : ℝ} (hs : 0 < s)
    (μ : Measure (Space d × Space d)) [IsFiniteMeasure μ]
    (hsep : ∀ᵐ z ∂μ, δ ≤ dist z.1 z.2 / s ∧ dist z.1 z.2 / s ≤ L)
    (A : Space d × Space d → ℂ) (hA : Measurable A) {C : ℝ}
    (hb : ∀ z, ‖A z‖ ≤ C) :
    (∫ z, (↑((dist z.1 z.2 / s)^j)⁻¹ : ℂ) * A z ∂μ) =
      ∫ ξ, spatialFourierCoeff (d := d) δ L hδ hL j ξ *
        ∫ z, spatialPairPhase s ξ z * A z ∂μ := by
  apply Eq.trans _ (spatialFourier_integral_swap δ L hδ hL j s μ A hA hb)
  apply integral_congr_ae
  filter_upwards [hsep] with z hz
  have hn : ‖s⁻¹ • (z.1-z.2)‖ = dist z.1 z.2 / s := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hs,dist_eq_norm,div_eq_inv_mul]
  rw [spatialAnnulusKernel_eq δ L hδ hL j (by simpa only [hn] using hz.1) (by simpa only [hn] using hz.2),hn,
    Complex.ofReal_inv]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem ChartSymbolControl.spatialMultiplier {n m : ℕ}
    {b : Space (n+2) → Sphere (n+2) → ℂ} {B D : ℝ}
    (h : ChartSymbolControl m b B D)
    (c : Space (n+2) → ℂ) (hc : Measurable c) (hcb : ∀ x, ‖c x‖ ≤ 1) :
    ChartSymbolControl m (fun x w => c x*b x w) B D := by
  refine ⟨(hc.comp measurable_fst).mul h.measurable,?_,?_,?_⟩
  · intro x w
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hcb x) (norm_nonneg _)).trans
      (by simpa only [one_mul] using h.bound x w)
  · intro x e y
    have he : rotatedChartAmplitude e (fun w => c x*b x w) y =
        fun u => c x*rotatedChartAmplitude e (b x) y u := rfl
    rw [he]
    exact contDiff_const.mul (h.smooth x e y)
  · intro e k hk x y hy u hu
    have he : rotatedChartAmplitude e (fun w => c x*b x w) y =
        fun u => c x*rotatedChartAmplitude e (b x) y u := rfl
    rw [he,iteratedDeriv_const_mul (c x) ((h.smooth x e y).of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top | exact le_top)).contDiffAt,
      norm_mul]
    exact (mul_le_mul_of_nonneg_right (hcb x) (norm_nonneg _)).trans
      (by simpa only [one_mul] using h.derivative e k hk x y hy u hu)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
theorem quadraticSpherePoint_norm {n : ℕ} {u : Space n} (hu : ‖u‖ ≤ 2) :
    ‖quadraticSpherePoint u‖ = 1 := by
  have hu2 := pow_le_pow_left₀ (norm_nonneg u) hu 2
  have harg : 0 ≤ 1-‖u‖^2/4 := by nlinarith
  have hs := Real.sq_sqrt harg
  have he := coordinateJoin_norm_sq (Real.sqrt (1-‖u‖^2/4) • u) (1-‖u‖^2/2)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, hs] at he
  change ‖quadraticSpherePoint u‖^2 = _ at he
  nlinarith [norm_nonneg (quadraticSpherePoint u)]
theorem quadraticSpherePoint_phase {n : ℕ} (u : Space n) :
    inner ℝ (quadraticSpherePoint u) (coordinateJoin (0 : Space n) 1) =
      1-‖u‖^2/2 := by
  simp [quadraticSpherePoint, coordinateJoin_inner]
theorem gnomonicChart_quadraticToGnomonic {n : ℕ} {u : Space n} (hu : ‖u‖ < 1) :
    (gnomonicChart (quadraticToGnomonic u) : Space (n+1)) = quadraticSpherePoint u := by
  let a : ℝ := 1-‖u‖^2/2
  have hu2 := (sq_lt_sq₀ (norm_nonneg u) (by norm_num : (0:ℝ) ≤ 1)).mpr hu
  have ha : 0 < a := by dsimp [a]; nlinarith
  have he : northLift (quadraticToGnomonic u) = a⁻¹ • quadraticSpherePoint u := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [northLift_zero, PiLp.smul_apply, smul_eq_mul,
        quadraticSpherePoint_zero_coord]
      change 1 = a⁻¹ * a
      exact (inv_mul_cancel₀ ha.ne').symm
    · simp only [northLift_succ, quadraticToGnomonic, PiLp.smul_apply, smul_eq_mul,
        quadraticSpherePoint_succ_coord]
      dsimp only [a]
      ring
  have hn : ‖northLift (quadraticToGnomonic u)‖ = a⁻¹ := by
    rw [he, norm_smul, quadraticSpherePoint_norm (hu.le.trans (by norm_num)),
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), mul_one]
  change ‖northLift (quadraticToGnomonic u)‖⁻¹ • northLift (quadraticToGnomonic u) = _
  rw [hn, he, smul_smul, inv_inv, mul_inv_cancel₀ ha.ne', one_smul]
theorem quadraticToGnomonic_injOn (n : ℕ) :
    Set.InjOn (@quadraticToGnomonic n) (Metric.ball (0 : Space n) 1) := by
  intro u hu v hv heq
  have hu' : ‖u‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hu
  have hv' : ‖v‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  have hp : quadraticSpherePoint u = quadraticSpherePoint v := by
    rw [← gnomonicChart_quadraticToGnomonic hu',
      ← gnomonicChart_quadraticToGnomonic hv', heq]
  have hzero := congrArg (fun z : Space (n+1) => z 0) hp
  simp only [quadraticSpherePoint_zero_coord] at hzero
  have hs : ‖u‖^2 = ‖v‖^2 := by linarith
  have hu2 := (sq_lt_sq₀ (norm_nonneg u) (by norm_num : (0:ℝ) ≤ 1)).mpr hu'
  have hq : Real.sqrt (1-‖u‖^2/4) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  apply PiLp.ext
  intro i
  have hi := congrArg (fun z : Space (n+1) => z i.succ) hp
  simp only [quadraticSpherePoint_succ_coord, ← hs] at hi
  exact mul_left_cancel₀ hq hi
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem compact_iteratedFDeriv_bound_at {f : E → F} {K : Set E}
    (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  have hc (i : ℕ) : ContinuousOn (iteratedFDeriv ℝ i f) K := by
    intro x hx
    exact ((hf x hx).continuousAt_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).continuousWithinAt
  choose A hA using fun i => hK.exists_bound_of_continuousOn (hc i)
  let C := ∑ i ∈ Finset.range (n+1), max 0 (A i)
  refine ⟨C,Finset.sum_nonneg (fun _ _ => le_max_left _ _),?_⟩
  intro i hi x hx
  apply (hA i x hx).trans
  apply (le_max_right 0 (A i)).trans
  exact Finset.single_le_sum (fun _ _ => le_max_left _ _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
theorem norm_iteratedFDeriv_mul_le_at {f g : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y => f y*g y) x‖ ≤
      ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*
        ‖iteratedFDeriv ℝ i f x‖*‖iteratedFDeriv ℝ (k-i) g x‖ := by
  obtain ⟨U,hU,hxU,hfU⟩ := hf.contDiffOn' (WithTop.coe_le_coe.mpr le_top : (k : ℕ∞ω) ≤ ∞) (by simp)
  obtain ⟨V,hV,hxV,hgV⟩ := hg.contDiffOn' (WithTop.coe_le_coe.mpr le_top : (k : ℕ∞ω) ≤ ∞) (by simp)
  let W := U ∩ V
  have hW : IsOpen W := hU.inter hV
  have hxW : x ∈ W := ⟨hxU,hxV⟩
  have hfU' : ContDiffOn ℝ k f U := by
    rw [insert_eq_of_mem (mem_univ x), univ_inter] at hfU
    exact hfU.of_le (by norm_cast)
  have hgV' : ContDiffOn ℝ k g V := by
    rw [insert_eq_of_mem (mem_univ x), univ_inter] at hgV
    exact hgV.of_le (by norm_cast)
  have hfW : ContDiffOn ℝ k f W := hfU'.mono inter_subset_left
  have hgW : ContDiffOn ℝ k g W := hgV'.mono inter_subset_right
  have hh := norm_iteratedFDerivWithin_mul_le hfW hgW hW.uniqueDiffOn hxW (le_refl (k : ℕ∞ω))
  have hre (j : ℕ) (a : E → ℂ) : iteratedFDerivWithin ℝ j a W x = iteratedFDeriv ℝ j a x :=
    iteratedFDerivWithin_of_isOpen j hW hxW
  simpa only [hre] using hh
theorem fixed_quadratic_geometry_bounds (n m k : ℕ) :
    ∃ Q C : ℝ, 0 ≤ Q ∧ 0 ≤ C ∧ ∀ j ≤ k, ∀ u : Space n, ‖u‖ ≤ 1 →
      ‖iteratedFDeriv ℝ j quadraticSpherePoint u‖ ≤ Q ∧
      ‖iteratedFDeriv ℝ j (quadraticChartDensity m) u‖ ≤ C := by
  obtain ⟨Q,hQ,hQb⟩ := compact_iteratedFDeriv_bound_at
    (isCompact_closedBall (0 : Space n) 1) (fun u hu =>
      quadraticSpherePoint_contDiffAt (by
        have hh : ‖u‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hu
        linarith)) k
  obtain ⟨C,hC,hCb⟩ := compact_iteratedFDeriv_bound_at
    (isCompact_closedBall (0 : Space n) 1) (fun u hu =>
      quadraticChartDensity_contDiffAt m (by
        have hh : ‖u‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hu
        linarith)) k
  refine ⟨Q,C,hQ,hC,?_⟩
  intro j hj u hu
  have hum : u ∈ closedBall (0 : Space n) 1 := by
    simpa only [mem_closedBall,dist_zero_right] using hu
  exact ⟨hQb j hj u hum,hCb j hj u hum⟩
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff
theorem offPoleCutoff_contDiff {d : ℕ} (e : Sphere d) :
    ContDiff ℝ ∞ (offPoleCutoff e) :=
  (contDiff_const.sub (poleCutoff_contDiff e)).sub (poleCutoff_contDiff _)
theorem poleCutoff_one {d : ℕ} (e : Sphere d) (x : Space d)
    (hx : ‖x-(e : Space d)‖ ≤ 1/8) : poleCutoff e x = 1 := by
  apply (capBump (1/4) (by norm_num) e).one_of_mem_closedBall
  change dist x (e : Space d) ≤ (1/4 : ℝ)/2
  rw [dist_eq_norm]
  convert hx using 1
  norm_num
theorem poleCutoff_zero {d : ℕ} (e : Sphere d) (x : Space d)
    (hx : 1/4 ≤ ‖x-(e : Space d)‖) : poleCutoff e x = 0 := by
  apply (capBump (1/4) (by norm_num) e).zero_of_le_dist
  simpa only [dist_eq_norm,capBump] using hx
theorem poleCutoff_support {d : ℕ} (e : Sphere d) (x : Space d)
    (hx : poleCutoff e x ≠ 0) : ‖x-(e : Space d)‖ < 1/4 := by
  by_contra h
  exact hx (poleCutoff_zero e x (le_of_not_gt h))
private theorem pole_distance_sum {d : ℕ} (e w : Sphere d) :
    2 ≤ ‖(w : Space d)-(e : Space d)‖ +
      ‖(w : Space d)-(oppositePole e : Space d)‖ := by
  have htwo : ‖(e : Space d)-(oppositePole e : Space d)‖ = 2 := by
    rw [oppositePole_coe,sub_neg_eq_add,← two_smul ℝ,norm_smul,sphere_norm]
    norm_num
  have h := norm_sub_le_norm_sub_add_norm_sub (e : Space d) (w : Space d)
    (oppositePole e : Space d)
  rwa [htwo,norm_sub_rev (e : Space d) (w : Space d)] at h
theorem offPoleCutoff_zero_near {d : ℕ} (e w : Sphere d)
    (hw : ‖(w : Space d)-(e : Space d)‖ ≤ 1/8) : offPoleCutoff e w = 0 := by
  have hs := pole_distance_sum e w
  have ho : poleCutoff (oppositePole e) w = 0 := poleCutoff_zero _ _ (by linarith)
  simp only [offPoleCutoff,poleCutoff_one e w hw,ho,sub_self]
theorem offPoleCutoff_opposite {d : ℕ} (e : Sphere d) :
    offPoleCutoff (oppositePole e) = offPoleCutoff e := by
  funext x
  simp only [offPoleCutoff,oppositePole_opposite]
  ring
theorem offPoleCutoff_gap {d : ℕ} (e w : Sphere d) (hw : offPoleCutoff e w ≠ 0) :
    (1 : ℝ)/16 ≤ ‖perpendicularPart (w : Space d) (e : Space d)‖ := by
  have hp : 1/8 < ‖(w : Space d)-(e : Space d)‖ := by
    by_contra h
    exact hw (offPoleCutoff_zero_near e w (le_of_not_gt h))
  have hm : 1/8 < ‖(w : Space d)-(oppositePole e : Space d)‖ := by
    by_contra h
    have hz := offPoleCutoff_zero_near (oppositePole e) w (le_of_not_gt h)
    rw [offPoleCutoff_opposite] at hz
    exact hw hz
  have hps := (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1/8) (norm_nonneg _)).mpr hp
  have hms := (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1/8) (norm_nonneg _)).mpr hm
  simp only [oppositePole_coe] at hms
  have hplus := norm_sub_sq_real (w : Space d) (e : Space d)
  have hminus := norm_sub_sq_real (w : Space d) (oppositePole e : Space d)
  rw [sphere_norm,sphere_norm] at hplus hminus
  rw [oppositePole_coe,inner_neg_right] at hminus
  let t := inner ℝ (w : Space d) (e : Space d)
  have ht₁ : 0 ≤ 127/128-t := by dsimp [t]; nlinarith
  have ht₂ : 0 ≤ 127/128+t := by dsimp [t]; nlinarith
  have ht := mul_nonneg ht₁ ht₂
  have hsq : ‖perpendicularPart (w : Space d) (e : Space d)‖^2 = 1-t^2 := by
    have hh := norm_sub_sq_real (e : Space d) (t • (w : Space d))
    rw [norm_smul,sphere_norm,sphere_norm,Real.norm_eq_abs,mul_one,
      sq_abs,real_inner_smul_right] at hh
    have hi : inner ℝ (e : Space d) (w : Space d) = t := by
      dsimp [t]
      exact real_inner_comm _ _
    rw [hi] at hh
    change ‖perpendicularPart (w : Space d) (e : Space d)‖^2 = _
    dsimp only [perpendicularPart]
    dsimp only [t] at hh ⊢
    nlinarith
  nlinarith [norm_nonneg (perpendicularPart (w : Space d) (e : Space d))]
theorem quadraticSpherePoint_dist_pole {n : ℕ} {u : Space n} (hu : ‖u‖ ≤ 2) :
    ‖quadraticSpherePoint u-coordinateJoin (0 : Space n) 1‖ = ‖u‖ := by
  have hp : ‖coordinateJoin (0 : Space n) 1‖ = 1 := by
    have h := coordinateJoin_norm_sq (0 : Space n) 1
    simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),one_pow] at h
    nlinarith [norm_nonneg (coordinateJoin (0 : Space n) 1)]
  have h := norm_sub_sq_real (quadraticSpherePoint u) (coordinateJoin (0 : Space n) 1)
  rw [quadraticSpherePoint_norm hu,hp,quadraticSpherePoint_phase] at h
  nlinarith [norm_nonneg (quadraticSpherePoint u-coordinateJoin (0 : Space n) 1),norm_nonneg u]
theorem quadraticToGnomonic_image_smallBall {n : ℕ} (x : Space n)
    (hx : ‖x‖ ≤ 1/2) :
    x ∈ quadraticToGnomonic '' ball (0 : Space n) 1 := by
  by_cases hx0 : x = 0
  · subst x
    exact ⟨0,by simp,by simp [quadraticToGnomonic]⟩
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let g : ℝ → ℝ := fun r => Real.sqrt (1-r^2/4)/(1-r^2/2)*r
  have hg : ContinuousOn g (Icc (0 : ℝ) 1) := by
    apply ContinuousOn.mul _ continuousOn_id
    apply ContinuousOn.div
    · exact (continuousOn_const.sub ((continuousOn_id.pow 2).div_const 4)).sqrt
    · exact continuousOn_const.sub ((continuousOn_id.pow 2).div_const 2)
    · intro r hr
      have hr2 : r^2 ≤ 1 := by
        simpa using (sq_le_sq₀ hr.1 (by norm_num : (0 : ℝ) ≤ 1)).mpr hr.2
      linarith
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : 1 ≤ g 1 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3/4)
    have hn := Real.sqrt_nonneg (3/4 : ℝ)
    have he : g 1 = 2*Real.sqrt (3/4 : ℝ) := by dsimp [g]; norm_num; ring
    rw [he]
    nlinarith
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hg
    (show ‖x‖ ∈ Icc (g 0) (g 1) from ⟨by rw [hg0]; exact hxn.le,hx.trans (by linarith)⟩)
  have hr1 : r < 1 := by
    apply lt_of_le_of_ne hr.2
    intro hrEq
    have he1 : g 1 = ‖x‖ := by simpa only [hrEq] using he
    linarith
  let u : Space n := (r/‖x‖) • x
  have hu : ‖u‖ = r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hr.1 hxn.le),div_mul_cancel₀ _ hxn.ne']
  refine ⟨u,by simpa only [mem_ball,dist_zero_right,hu] using hr1,?_⟩
  change (Real.sqrt (1-‖u‖^2/4)/(1-‖u‖^2/2)) • u = x
  rw [hu]
  change (Real.sqrt (1-r^2/4)/(1-r^2/2)) • ((r/‖x‖) • x) = x
  rw [smul_smul]
  have hc : (Real.sqrt (1-r^2/4)/(1-r^2/2))*(r/‖x‖) = 1 := by
    apply (mul_right_cancel₀ hxn.ne')
    calc
      _ = (Real.sqrt (1-r^2/4)/(1-r^2/2))*r := by field_simp
      _ = ‖x‖ := he
      _ = 1*‖x‖ := (one_mul _).symm
  rw [hc,one_smul]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open InnerProductSpace
open scoped Topology
theorem euclidean_iterated_laplacian_congr {n : ℕ} {f g : Space n → ℂ}
    {x : Space n} (h : f =ᶠ[𝓝 x] g) (j : ℕ) :
    ((Laplacian.laplacian : (Space n → ℂ) → (Space n → ℂ))^[j] f) =ᶠ[𝓝 x]
      ((Laplacian.laplacian : (Space n → ℂ) → (Space n → ℂ))^[j] g) := by
  induction j with
  | zero => exact h
  | succ j hj =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact laplacian_congr_nhds hj
theorem quadraticJetCoefficient_congr {n : ℕ} {f g : Space n → ℂ}
    (h : f =ᶠ[𝓝 (0 : Space n)] g) (j : ℕ) :
    quadraticJetCoefficient j f = quadraticJetCoefficient j g := by
  unfold quadraticJetCoefficient
  rw [(euclidean_iterated_laplacian_congr h j).self_of_nhds]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
private theorem radial_derivative_algebra (s q a : ℝ) (hq : q ≠ 0)
    (ha : a ≠ 0) (has : a = 1-s/2) (hqs : q^2 = 1-s/4) :
    ((-1/4)/(2*q)*a - q*(-1/2))/a^2 = (6-s)/(16*q*a^2) := by
  field_simp [hq, ha]
  nlinarith
private theorem radial_eigenvalue_algebra (s q a : ℝ) (hq : q ≠ 0)
    (ha : a ≠ 0) (has : a = 1-s/2) (hqs : q^2 = 1-s/4) :
    q/a + 2*s*((6-s)/(16*q*a^2)) = 1/(q*a^2) := by
  field_simp [hq, ha]
  rw [has]
  ring_nf
  rw [hqs]
  ring
theorem quadraticRadialFactor_hasDerivAt {s : ℝ} (hs : s < 1) :
    HasDerivAt quadraticRadialFactor (quadraticRadialDerivative s) s := by
  have hq : 0 < Real.sqrt (1-s/4) := Real.sqrt_pos.mpr (by linarith)
  have ha : 0 < 1-s/2 := by linarith
  have hb : HasDerivAt (fun t : ℝ => 1-t/4) (-1/4) s := by
    convert (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).div_const 4) using 1 <;>
      first | rfl | norm_num
  have hc : HasDerivAt (fun t : ℝ => 1-t/2) (-1/2) s := by
    convert (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).div_const 2) using 1 <;>
      first | rfl | norm_num
  have hh := (hb.sqrt (by linarith : 1-s/4 ≠ 0)).div hc ha.ne'
  have he := radial_derivative_algebra s (Real.sqrt (1-s/4)) (1-s/2) hq.ne' ha.ne' rfl
    (Real.sq_sqrt (show 0 ≤ 1-s/4 by linarith))
  exact hh.congr_deriv he
theorem quadraticToGnomonic_hasFDerivAt {n : ℕ} {u : Space n} (hu : ‖u‖ < 1) :
    HasFDerivAt quadraticToGnomonic (quadraticCoordinateDifferential u) u := by
  have hu2 : ‖u‖^2 < 1 := by
    simpa using (sq_lt_sq₀ (norm_nonneg u) (by norm_num : (0:ℝ) ≤ 1)).mpr hu
  have hφ := (quadraticRadialFactor_hasDerivAt hu2).hasFDerivAt.comp u
    (hasStrictFDerivAt_norm_sq u).hasFDerivAt
  have hF := hφ.smul (hasFDerivAt_id u)
  apply hF.congr_fderiv
  ext v
  simp [quadraticCoordinateDifferential,
    ContinuousLinearMap.toSpanSingleton_apply, smul_smul, mul_comm, mul_left_comm]
theorem quadratic_radial_eigenvalue {s : ℝ} (hs : s < 1) :
    quadraticRadialFactor s + 2*s*quadraticRadialDerivative s =
      1 / (Real.sqrt (1-s/4) * (1-s/2)^2) := by
  have hq : 0 < Real.sqrt (1-s/4) := Real.sqrt_pos.mpr (by linarith)
  have ha : 0 < 1-s/2 := by linarith
  exact radial_eigenvalue_algebra s (Real.sqrt (1-s/4)) (1-s/2) hq.ne' ha.ne' rfl
    (Real.sq_sqrt (show 0 ≤ 1-s/4 by linarith))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Matrix
private theorem radial_matrix_det (n : ℕ) (u : Space n) {a b : ℝ} (ha : a ≠ 0) :
    (a • (1 : Matrix (Fin n) (Fin n) ℝ) +
      b • vecMulVec (fun i => u i) (fun i => u i)).det =
        a^n * (1 + b/a * ‖u‖^2) := by
  have he : a • (1 : Matrix (Fin n) (Fin n) ℝ) +
      b • vecMulVec (fun i => u i) (fun i => u i) =
      a • (1 + vecMulVec (fun i => b/a*u i) (fun i => u i)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
    field_simp
  rw [he, Matrix.det_smul, vecMulVec_eq Unit,
    det_one_add_replicateCol_mul_replicateRow]
  simp only [Fintype.card_fin]
  congr 2
  rw [EuclideanSpace.real_norm_sq_eq, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem quadraticCoordinateDifferential_det {n : ℕ} {u : Space n} (hu : ‖u‖ < 1) :
    (quadraticCoordinateDifferential u).det =
      (quadraticRadialFactor (‖u‖^2))^n *
        (1 + (2 * quadraticRadialDerivative (‖u‖^2)) /
          quadraticRadialFactor (‖u‖^2) * ‖u‖^2) := by
  have hu2 : ‖u‖^2 < 1 := by
    simpa using (sq_lt_sq₀ (norm_nonneg u) (by norm_num : (0:ℝ) ≤ 1)).mpr hu
  have hφ : quadraticRadialFactor (‖u‖^2) ≠ 0 := by
    unfold quadraticRadialFactor
    exact div_ne_zero (Real.sqrt_pos.mpr (by linarith)).ne' (by linarith)
  let B := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  change LinearMap.det (quadraticCoordinateDifferential u).toLinearMap = _
  rw [← LinearMap.det_toMatrix B]
  have hmatrix : LinearMap.toMatrix B B (quadraticCoordinateDifferential u).toLinearMap =
      quadraticRadialFactor (‖u‖^2) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (2 * quadraticRadialDerivative (‖u‖^2)) •
          vecMulVec (fun i => u i) (fun i => u i) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, B, quadraticCoordinateDifferential,
      ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
      LinearMap.add_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      OrthonormalBasis.coe_toBasis, map_add, map_smul, smul_eq_mul,
      Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply]
    simp only [EuclideanSpace.basisFun_apply, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      innerSL_apply_apply, EuclideanSpace.inner_single_right,
      PiLp.single_apply, Matrix.one_apply, starRingEnd_apply, star_trivial]
    split_ifs <;> ring
  rw [hmatrix]
  exact radial_matrix_det n u hφ
private theorem radial_det_factor (m : ℕ) {a : ℝ} (ha : a ≠ 0) (b s : ℝ) :
    a^(m+2) * (1+b/a*s) = a^(m+1) * (a+b*s) := by
  rw [show m+2 = (m+1)+1 by omega, pow_succ]
  field_simp
private theorem radial_quotient_factor (m : ℕ) (q a : ℝ)
    (hq : q ≠ 0) (ha : a ≠ 0) :
    (q/a)^(m+1) * (1/(q*a^2)) = q^m/a^(m+3) := by
  rw [div_pow, pow_succ, show m+3 = (m+1)+2 by omega, pow_add]
  field_simp
  rw [show m+1+2 = m+3 by omega, pow_add]
theorem quadraticCoordinateDifferential_det_explicit (m : ℕ) {u : Space (m+2)}
    (hu : ‖u‖ < 1) :
    (quadraticCoordinateDifferential u).det =
      (Real.sqrt (1-‖u‖^2/4))^m / (1-‖u‖^2/2)^(m+3) := by
  have hu2 : ‖u‖^2 < 1 := by
    simpa using (sq_lt_sq₀ (norm_nonneg u) (by norm_num : (0:ℝ) ≤ 1)).mpr hu
  have hq : 0 < Real.sqrt (1-‖u‖^2/4) := Real.sqrt_pos.mpr (by linarith)
  have ha : 0 < 1-‖u‖^2/2 := by linarith
  have hφ : quadraticRadialFactor (‖u‖^2) ≠ 0 := div_ne_zero hq.ne' ha.ne'
  rw [quadraticCoordinateDifferential_det hu, radial_det_factor m hφ]
  have he : quadraticRadialFactor (‖u‖^2) +
      2 * quadraticRadialDerivative (‖u‖^2) * ‖u‖^2 =
      1 / (Real.sqrt (1-‖u‖^2/4) * (1-‖u‖^2/2)^2) := by
    convert quadratic_radial_eigenvalue hu2 using 1 <;> (first | rfl | ring)
  rw [he]
  exact radial_quotient_factor m _ _ hq.ne' ha.ne'
theorem quadraticCoordinateDifferential_det_pos (m : ℕ) {u : Space (m+2)}
    (hu : ‖u‖ < 1) : 0 < (quadraticCoordinateDifferential u).det := by
  rw [quadraticCoordinateDifferential_det_explicit m hu]
  have hu2 : ‖u‖^2 < 1 := by
    simpa using (sq_lt_sq₀ (norm_nonneg u) (by norm_num : (0:ℝ) ≤ 1)).mpr hu
  exact div_pos (pow_pos (Real.sqrt_pos.mpr (by linarith)) _)
    (pow_pos (by linarith) _)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem quadratic_gnomonic_density {n : ℕ} {u : Space n} (hu : ‖u‖ < 1) :
    gnomonicDensity (quadraticToGnomonic u) = (1-‖u‖^2/2)^(n+1) := by
  let a : ℝ := 1-‖u‖^2/2
  have hu2 : ‖u‖^2 < 1 := by
    simpa using (sq_lt_sq₀ (norm_nonneg u) (by norm_num : (0:ℝ) ≤ 1)).mpr hu
  have ha : 0 < a := by dsimp [a]; linarith
  have hp := congrArg (fun x : Space (n+1) => x 0)
    (gnomonicChart_quadraticToGnomonic hu)
  simp only [gnomonicChart_zero, quadraticSpherePoint_zero_coord] at hp
  have hn : ‖northLift (quadraticToGnomonic u)‖ = a⁻¹ := by
    have hi := congrArg Inv.inv hp
    simpa only [inv_inv] using hi
  unfold gnomonicDensity
  rw [← northLift_norm_sq, hn]
  change ((a⁻¹)^2)^(-((n+1 : ℕ) : ℝ)/2) = a^(n+1)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr ha.le),
    Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]
  convert Real.rpow_natCast a (n+1) using 1
  congr 1
  push_cast
  ring
theorem quadratic_jacobian_density (m : ℕ) {u : Space (m+2)} (hu : ‖u‖ < 1) :
    |(quadraticCoordinateDifferential u).det| *
      gnomonicDensity (quadraticToGnomonic u) = (Real.sqrt (1-‖u‖^2/4))^m := by
  rw [abs_of_pos (quadraticCoordinateDifferential_det_pos m hu),
    quadraticCoordinateDifferential_det_explicit m hu, quadratic_gnomonic_density hu]
  have hu2 : ‖u‖^2 < 1 := by
    simpa using (sq_lt_sq₀ (norm_nonneg u) (by norm_num : (0:ℝ) ≤ 1)).mpr hu
  have ha : 1-‖u‖^2/2 ≠ 0 := by linarith
  have hn : (m+2)+1 = m+3 := by omega
  rw [hn, div_mul_cancel₀ _ (pow_ne_zero _ ha)]
theorem quadratic_sphere_integral (hpublished : PublishedGnomonicSurface)
    (m : ℕ) (f : Sphere (m+3) → ℂ) (hf : Measurable f)
    (hs : ∀ w, w ∉ northHemisphere (m+2) → f w = 0)
    (hchart : ∀ x : Space (m+2),
      x ∉ quadraticToGnomonic '' Metric.ball (0 : Space (m+2)) 1 →
        f (gnomonicChart x) = 0) :
    (∫ w, f w ∂sphereMeasure (m+3)) =
      ∫ u in Metric.ball (0 : Space (m+2)) 1,
        (Real.sqrt (1-‖u‖^2/4))^m • f (gnomonicChart (quadraticToGnomonic u)) := by
  rw [gnomonic_sphere_integral hpublished (by omega) f hf hs]
  let U := Metric.ball (0 : Space (m+2)) 1
  let g : Space (m+2) → ℂ := fun x => gnomonicDensity x • f (gnomonicChart x)
  have hg : ∀ x, x ∉ quadraticToGnomonic '' U → g x = 0 := by
    intro x hx
    simp only [g, hchart x hx, smul_zero]
  change (∫ x, g x) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
    (fun u hu => (quadraticToGnomonic_hasFDerivAt (by
      simpa only [U, Metric.mem_ball, dist_zero_right] using hu)).hasFDerivWithinAt)
    (quadraticToGnomonic_injOn (m+2)) g]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet U from measurableSet_ball)] with u hu
  have hu' : ‖u‖ < 1 := by simpa only [U, Metric.mem_ball, dist_zero_right] using hu
  simp only [g, smul_smul, quadratic_jacobian_density m hu']
theorem quadratic_sphere_oscillatory_integral (hpublished : PublishedGnomonicSurface)
    (m : ℕ) (Λ : ℝ) (b : Sphere (m+3) → ℂ) (hb : Measurable b)
    (hs : ∀ w, w ∉ northHemisphere (m+2) → b w = 0)
    (hchart : ∀ x : Space (m+2),
      x ∉ quadraticToGnomonic '' Metric.ball (0 : Space (m+2)) 1 →
        b (gnomonicChart x) = 0) :
    (∫ w : Sphere (m+3),
      Complex.exp (Complex.I*(Λ : ℂ)*
        (inner ℝ (w : Space (m+3)) (coordinateJoin (0 : Space (m+2)) 1) : ℂ)) * b w
      ∂sphereMeasure (m+3)) =
    Complex.exp (Complex.I*(Λ : ℂ)) *
      ∫ u in Metric.ball (0 : Space (m+2)) 1,
        Complex.exp (-(Complex.I*(Λ : ℂ)/2)*(‖u‖^2 : ℝ)) *
          ((Real.sqrt (1-‖u‖^2/4))^m : ℂ) * b (gnomonicChart (quadraticToGnomonic u)) := by
  let f : Sphere (m+3) → ℂ := fun w =>
    Complex.exp (Complex.I*(Λ : ℂ)*
      (inner ℝ (w : Space (m+3)) (coordinateJoin (0 : Space (m+2)) 1) : ℂ)) * b w
  have hf : Measurable f := by
    apply Measurable.mul _ hb
    fun_prop
  have hfs : ∀ w, w ∉ northHemisphere (m+2) → f w = 0 := by
    intro w hw
    simp only [f, hs w hw, mul_zero]
  have hfc : ∀ x : Space (m+2),
      x ∉ quadraticToGnomonic '' Metric.ball (0 : Space (m+2)) 1 →
        f (gnomonicChart x) = 0 := by
    intro x hx
    simp only [f, hchart x hx, mul_zero]
  change (∫ w, f w ∂sphereMeasure (m+3)) = _
  rw [quadratic_sphere_integral hpublished m f hf hfs hfc, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_ball :
    MeasurableSet (Metric.ball (0 : Space (m+2)) 1))] with u hu
  have hu' : ‖u‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hu
  have hp : inner ℝ (gnomonicChart (quadraticToGnomonic u) : Space (m+3))
      (coordinateJoin (0 : Space (m+2)) 1) = 1-‖u‖^2/2 := by
    rw [gnomonicChart_quadraticToGnomonic hu', quadraticSpherePoint_phase]
  have he : Complex.I*(Λ : ℂ)*((1-‖u‖^2/2 : ℝ) : ℂ) =
      Complex.I*(Λ : ℂ) + -(Complex.I*(Λ : ℂ)/2)*(‖u‖^2 : ℝ) := by
    push_cast
    ring
  simp only [f, hp, he, Complex.exp_add, Complex.real_smul, Complex.ofReal_pow]
  ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory Metric
open scoped BigOperators ContDiff
theorem quadraticAmplitude_tsupport (m : ℕ) (b : Sphere (m+3) → ℂ) :
    tsupport (quadraticAmplitude m b) ⊆ Metric.closedBall (0 : Space (m+2)) 1 := by
  apply closure_minimal _ isClosed_closedBall
  exact Set.support_indicator_subset.trans Metric.ball_subset_closedBall
theorem quadraticAmplitude_contDiff (m : ℕ) (b : Sphere (m+3) → ℂ)
    (hb : ContDiffOn ℝ ∞
      (fun u : Space (m+2) => b (gnomonicChart (quadraticToGnomonic u)))
      (Metric.ball (0 : Space (m+2)) 1))
    (hmask : ∀ u : Space (m+2), (1:ℝ)/2 ≤ ‖u‖ → ‖u‖ < 1 →
      b (gnomonicChart (quadraticToGnomonic u)) = 0) :
    ContDiff ℝ ∞ (quadraticAmplitude m b) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : ‖u‖ < 1
  · have hum : u ∈ Metric.ball (0 : Space (m+2)) 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hu
    have hsq : ‖u‖^2 < 1 := by
      simpa using (sq_lt_sq₀ (norm_nonneg u) (by norm_num : (0:ℝ) ≤ 1)).mpr hu
    have hd : ContDiffAt ℝ ∞
        (fun v : Space (m+2) => ((Real.sqrt (1-‖v‖^2/4))^m : ℂ)) u := by
      apply ContDiffAt.pow
      exact Complex.ofRealCLM.contDiff.comp_contDiffAt u
        ((contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt.div_const 4)).sqrt
          (by linarith : 1-‖u‖^2/4 ≠ 0))
    apply (hd.mul ((hb u hum).contDiffAt (isOpen_ball.mem_nhds hum))).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hum] with v hv
    simp only [quadraticAmplitude, indicator_of_mem hv]
  · have hlarge : (1:ℝ)/2 < ‖u‖ := by linarith
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlarge] with v hv
    by_cases hvin : v ∈ Metric.ball (0 : Space (m+2)) 1
    · have hvnorm : ‖v‖ < 1 := by
        simpa only [Metric.mem_ball, dist_zero_right] using hvin
      simp only [quadraticAmplitude, indicator_of_mem hvin,
        hmask v (le_of_lt hv) hvnorm, mul_zero]
    · simp only [quadraticAmplitude, indicator_of_notMem hvin]
theorem quadraticSphereOscillation_eq (hgnomonic : PublishedGnomonicSurface)
    (m : ℕ) (Λ : ℝ) (b : Sphere (m+3) → ℂ) (hb : Measurable b)
    (hs : ∀ w, w ∉ northHemisphere (m+2) → b w = 0)
    (hchart : ∀ x : Space (m+2),
      x ∉ quadraticToGnomonic '' Metric.ball (0 : Space (m+2)) 1 →
        b (gnomonicChart x) = 0) :
    quadraticSphereOscillation m Λ b = Complex.exp (Complex.I*(Λ : ℂ)) *
      ∫ u : Space (m+2), Complex.exp (-(Complex.I*(Λ : ℂ)/2)*(‖u‖^2 : ℝ)) *
        quadraticAmplitude m b u := by
  rw [quadraticSphereOscillation,
    quadratic_sphere_oscillatory_integral hgnomonic m Λ b hb hs hchart]
  congr 1
  have heq : (fun u : Space (m+2) =>
      Complex.exp (-(Complex.I*(Λ : ℂ)/2)*(‖u‖^2 : ℝ)) * quadraticAmplitude m b u) =
      (Metric.ball (0 : Space (m+2)) 1).indicator (fun u =>
        Complex.exp (-(Complex.I*(Λ : ℂ)/2)*(‖u‖^2 : ℝ)) *
          ((Real.sqrt (1-‖u‖^2/4))^m : ℂ) *
            b (gnomonicChart (quadraticToGnomonic u))) := by
    funext u
    by_cases hu : u ∈ Metric.ball (0 : Space (m+2)) 1
    · simp [quadraticAmplitude, hu, mul_assoc]
    · simp [quadraticAmplitude, hu]
  rw [heq, integral_indicator measurableSet_ball]
theorem quadraticSphereOscillation_remainder
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m J : ℕ) (hJ : 1 ≤ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Sphere (m+3) → ℂ), Measurable b →
      (∀ w, w ∉ northHemisphere (m+2) → b w = 0) →
      (∀ x : Space (m+2),
        x ∉ quadraticToGnomonic '' Metric.ball (0 : Space (m+2)) 1 →
          b (gnomonicChart x) = 0) →
      ContDiff ℝ ∞ (quadraticAmplitude m b) →
      ∀ B : ℝ, 0 ≤ B →
        (∀ k ≤ 2*J+(m+2)+1, ∀ x,
          ‖iteratedFDeriv ℝ k (quadraticAmplitude m b) x‖ ≤ B) →
        ∀ Λ : ℝ, 1 ≤ Λ →
          ‖((Λ ^ (((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ) *
              Complex.exp (-(Complex.I*(Λ : ℂ))) * quadraticSphereOscillation m Λ b -
            ∑ j ∈ Finset.range J,
              ((Λ ^ (-(j : ℝ)) : ℝ) : ℂ) *
                quadraticJetCoefficient j (quadraticAmplitude m b)‖ ≤
            C * Λ ^ (-(J : ℝ)) * B := by
  obtain ⟨C, hC, hrem⟩ := hquadratic (m+2) J (by omega) hJ
  refine ⟨C, hC, ?_⟩
  intro b hb hs hchart ha B hB hder Λ hΛ
  have he := quadraticSphereOscillation_eq hgnomonic m Λ b hb hs hchart
  rw [he]
  have hcancel : Complex.exp (-(Complex.I*(Λ : ℂ))) *
      Complex.exp (Complex.I*(Λ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  have halg (s z : ℂ) : s * Complex.exp (-(Complex.I*(Λ : ℂ))) *
      (Complex.exp (Complex.I*(Λ : ℂ)) * z) = s*z := by
    rw [mul_assoc, ← mul_assoc (Complex.exp _), hcancel, one_mul]
  rw [halg]
  exact hrem (quadraticAmplitude m b) ha (quadraticAmplitude_tsupport m b) B hB hder Λ hΛ
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped RealInnerProductSpace ContDiff
theorem stationaryPoleRotation_pole {n : ℕ} (e : Sphere (n+1)) :
    stationaryPoleRotation e (gnomonicChart (0 : Space n)) = (e : Space (n+1)) := by
  have h := Submodule.reflection_sub
    (v := (gnomonicChart (0 : Space n) : Space (n+1))) (w := -(e : Space (n+1)))
    (by rw [norm_neg, sphere_norm, sphere_norm])
  rw [sub_neg_eq_add, Submodule.reflection_orthogonal_apply] at h
  exact neg_injective h
theorem stationaryPoleRotation_apply {n : ℕ} (e : Sphere (n+1)) (x : Space (n+1)) :
    stationaryPoleRotation e x =
      poleRotationFormula (gnomonicChart (0 : Space n)) e x := by
  rw [stationaryPoleRotation, Submodule.reflection_singleton_apply]
  simp [poleRotationFormula, two_smul, two_mul, add_div, add_smul]
theorem gnomonicChart_zero_pole (n : ℕ) :
    (gnomonicChart (0 : Space n) : Space (n+1)) = coordinateJoin (0 : Space n) 1 := by
  have hn : ‖northLift (0 : Space n)‖ = 1 := by
    have h : ‖northLift (0 : Space n)‖^2 = 1 := by
      simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using
        northLift_norm_sq (0 : Space n)
    nlinarith [norm_nonneg (northLift (0 : Space n))]
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [gnomonicChart_zero, hn]
    simp [coordinateJoin_eq]
  · simp [gnomonicChart_succ, coordinateJoin_eq]
theorem sphereOscillation_rotate (m : ℕ) (Λ : ℝ) (e : Sphere (m+3))
    (b : Sphere (m+3) → ℂ) :
    sphereOscillation Λ e b = quadraticSphereOscillation m Λ
      (fun w => b (sphereMap (stationaryPoleRotation e) w)) := by
  let T := stationaryPoleRotation e
  rw [sphereOscillation, ← sphere_integral_rotation T]
  unfold quadraticSphereOscillation
  apply integral_congr_ae
  filter_upwards with w
  have hp : (e : Space (m+3)) = T (gnomonicChart (0 : Space (m+2))) :=
    (stationaryPoleRotation_pole e).symm
  have hi : inner ℝ (sphereMap T w : Space (m+3)) (e : Space (m+3)) =
      inner ℝ (w : Space (m+3)) (coordinateJoin (0 : Space (m+2)) 1) := by
    change inner ℝ (T (w : Space (m+3))) (e : Space (m+3)) = _
    rw [hp, T.inner_map_map, gnomonicChart_zero_pole]
  rw [hi]
theorem sphereOscillation_neg {d : ℕ} (Λ : ℝ) (e : Sphere d) (b : Sphere d → ℂ) :
    sphereOscillation (-Λ) e b =
      star (sphereOscillation Λ e (fun w => star (b w))) := by
  rw [sphereOscillation, sphereOscillation]
  simp only [← starRingEnd_apply]
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with w
  simp only [map_mul, Complex.conj_conj, ← Complex.exp_conj,
    Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  congr 2
  ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff Topology
theorem unmaskedStationaryAmplitude_contDiffAt (m : ℕ) {B : Space (m+3) → ℂ}
    (hB : ContDiff ℝ ∞ B) {e : Space (m+3)} {u : Space (m+2)}
    (he : (gnomonicChart (0 : Space (m+2)) : Space (m+3)) + e ≠ 0)
    (hu : ‖u‖ < 1) : ContDiffAt ℝ ∞ (unmaskedStationaryAmplitude m B) (e,u) := by
  have hu2 : ‖u‖^2 < 1 := by
    simpa using (sq_lt_sq₀ (norm_nonneg u) (by norm_num : (0:ℝ) ≤ 1)).mpr hu
  have hd : ContDiffAt ℝ ∞
      (fun v : Space (m+2) => ((Real.sqrt (1-‖v‖^2/4))^m : ℂ)) u := by
    apply ContDiffAt.pow
    exact Complex.ofRealCLM.contDiff.comp_contDiffAt u
      ((contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt.div_const 4)).sqrt
        (by linarith : 1-‖u‖^2/4 ≠ 0))
  have hq := (quadraticSpherePoint_contDiffAt (hu.trans (by norm_num))).comp (e,u)
    contDiffAt_snd
  have hr := (poleRotationFormula_contDiffAt
    (gnomonicChart (0 : Space (m+2))) e (quadraticSpherePoint u) he).comp (e,u)
      (contDiffAt_fst.prodMk hq)
  exact (hd.comp (e,u) contDiffAt_snd).mul (hB.contDiffAt.comp (e,u) hr)
theorem actualStationaryCoefficient_contDiffAt (m j : ℕ) {B : Space (m+3) → ℂ}
    (hB : ContDiff ℝ ∞ B) {e : Space (m+3)}
    (he : (gnomonicChart (0 : Space (m+2)) : Space (m+3)) + e ≠ 0) :
    ContDiffAt ℝ ∞ (actualStationaryCoefficient m j B) e := by
  exact quadraticJetCoefficient_contDiffAt
    (unmaskedStationaryAmplitude_contDiffAt m hB he (by simp)) j
theorem actualStationaryCoefficient_eq (m j : ℕ) (B : Space (m+3) → ℂ)
    (e : Sphere (m+3)) :
    actualStationaryCoefficient m j B e =
      quadraticJetCoefficient j (quadraticAmplitude m
        (fun w => B (sphereMap (stationaryPoleRotation e) w))) := by
  apply quadraticJetCoefficient_congr
  filter_upwards [isOpen_ball.mem_nhds (by simp : (0 : Space (m+2)) ∈ ball 0 1)] with u hu
  have hu' : ‖u‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hu
  simp only [unmaskedStationaryAmplitude, quadraticAmplitude, indicator_of_mem hu]
  congr 1
  congr 1
  rw [← stationaryPoleRotation_apply, ← gnomonicChart_quadraticToGnomonic hu']
  rfl
@[simp] theorem actualStationaryCoefficient_zero (m : ℕ) (B : Space (m+3) → ℂ)
    (e : Sphere (m+3)) :
    actualStationaryCoefficient m 0 B e = sphereStationaryConstant (m+2) * B e := by
  rw [actualStationaryCoefficient_eq, quadraticJetCoefficient_amplitude_zero]
  change _ * B (stationaryPoleRotation e (gnomonicChart (0 : Space (m+2)))) = _
  rw [stationaryPoleRotation_pole]
theorem actualStationaryCoefficient_local (m j : ℕ) {B G : Space (m+3) → ℂ}
    (e : Sphere (m+3)) (hBG : B =ᶠ[𝓝 (e : Space (m+3))] G) :
    actualStationaryCoefficient m j B e = actualStationaryCoefficient m j G e := by
  apply quadraticJetCoefficient_congr
  let γ : Space (m+2) → Space (m+3) :=
    fun u => stationaryPoleRotation e (quadraticSpherePoint u)
  have hq0 : quadraticSpherePoint (0 : Space (m+2)) =
      (gnomonicChart (0 : Space (m+2)) : Space (m+3)) := by
    simpa [quadraticToGnomonic] using
      (gnomonicChart_quadraticToGnomonic (u := (0 : Space (m+2))) (by simp)).symm
  have hγ0 : γ 0 = (e : Space (m+3)) := by
    change stationaryPoleRotation e (quadraticSpherePoint 0) = _
    rw [hq0, stationaryPoleRotation_pole]
  have hγ : Filter.Tendsto γ (𝓝 (0 : Space (m+2))) (𝓝 (e : Space (m+3))) := by
    rw [← hγ0]
    exact (stationaryPoleRotation e).continuous.continuousAt.comp
      (quadraticSpherePoint_contDiffAt (u := (0 : Space (m+2))) (by simp)).continuousAt
  filter_upwards [hBG.comp_tendsto hγ] with u hu
  simp only [unmaskedStationaryAmplitude, ← stationaryPoleRotation_apply]
  rw [show B (stationaryPoleRotation e (quadraticSpherePoint u)) =
    G (stationaryPoleRotation e (quadraticSpherePoint u)) from hu]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem small_cap_chart_displacement {w h : E} (hw : ‖w‖ = 1)
    (horth : inner ℝ w h = 0) {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ ≤ 1/2)
    (hcap : ‖‖w+h‖⁻¹ • (w+h)-w‖ ≤ δ) : ‖h‖ ≤ 2*δ := by
  have hne := tangent_chart_nonzero hw horth
  have hr : 0 < ‖w+h‖ := norm_pos_iff.mpr hne
  have he : perpendicularPart w (‖w+h‖⁻¹ • (w+h)-w) = ‖w+h‖⁻¹ • h := by
    simp only [perpendicularPart,inner_sub_right,real_inner_smul_right,inner_add_right,
      real_inner_self_eq_norm_sq,hw,one_pow,horth,add_zero,mul_one]
    module
  have hp := (norm_perpendicularPart_le hw (‖w+h‖⁻¹ • (w+h)-w)).trans hcap
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)] at hp
  have hh : ‖h‖ ≤ ‖w+h‖*δ := by
    have hh := mul_le_mul_of_nonneg_left hp hr.le
    rwa [← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul] at hh
  have ht : ‖w+h‖ ≤ 1+‖h‖ := by simpa only [hw] using norm_add_le w h
  have hbound := hh.trans (mul_le_mul_of_nonneg_right ht hδ)
  have hm : δ*‖h‖ ≤ (1/2 : ℝ)*‖h‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg h)
  nlinarith
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ContDiff Topology
theorem gnomonic_small_cap_coordinates {n : ℕ} (x : Space n) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1/2)
    (hcap : ‖(gnomonicChart x : Space (n+1))-coordinateJoin (0 : Space n) 1‖ ≤ δ) :
    ‖x‖ ≤ 2*δ := by
  let p := coordinateJoin (0 : Space n) 1
  let h := coordinateJoin x 0
  have hp : ‖p‖ = 1 := by
    change ‖coordinateJoin (0 : Space n) 1‖ = 1
    rw [← gnomonicChart_zero_pole]
    exact sphere_norm _
  have horth : inner ℝ p h = 0 := by simp [p,h,coordinateJoin_inner]
  have hh : ‖h‖ = ‖x‖ := by
    change ‖coordinateJoin x 0‖ = ‖x‖
    have he := coordinateJoin_norm_sq x 0
    simp only [zero_pow (by decide : 2 ≠ 0),zero_add] at he
    nlinarith [norm_nonneg (coordinateJoin x 0),norm_nonneg x]
  have hsplit : northLift x = p+h := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp [p,h,northLift,coordinateJoin_eq]
  have hc : ‖‖p+h‖⁻¹ • (p+h)-p‖ ≤ δ := by
    simpa only [gnomonicChart,hsplit] using hcap
  rw [← hh]
  exact small_cap_chart_displacement hp horth hδ hδsmall hc
private theorem fixed_cap_mem_north {n : ℕ} (w : Sphere (n+1))
    (hw : ‖(w : Space (n+1))-coordinateJoin (0 : Space n) 1‖ ≤ 1/4) :
    w ∈ northHemisphere n := by
  have hp : ‖coordinateJoin (0 : Space n) 1‖ = 1 := by
    rw [← gnomonicChart_zero_pole]
    exact sphere_norm _
  have hi : inner ℝ (w : Space (n+1)) (coordinateJoin (0 : Space n) 1) =
      (w : Space (n+1)) 0 := by
    rw [PiLp.inner_apply,Fin.sum_univ_succ]
    simp [coordinateJoin_eq]
  have he := norm_sub_sq_real (w : Space (n+1)) (coordinateJoin (0 : Space n) 1)
  rw [sphere_norm,hp,hi] at he
  change 0 < (w : Space (n+1)) 0
  nlinarith [norm_nonneg ((w : Space (n+1))-coordinateJoin (0 : Space n) 1)]
theorem rotated_cap_quadratic_support (m : ℕ) (e : Sphere (m+3))
    (b : Sphere (m+3) → ℂ)
    (hcap : ∀ w, b w ≠ 0 → ‖(w : Space (m+3))-(e : Space (m+3))‖ ≤ 1/4) :
    let T := stationaryPoleRotation e
    (∀ w, w ∉ northHemisphere (m+2) → b (sphereMap T w) = 0) ∧
    (∀ x : Space (m+2), x ∉ quadraticToGnomonic '' ball (0 : Space (m+2)) 1 →
      b (sphereMap T (gnomonicChart x)) = 0) ∧
    (∀ u : Space (m+2), 1/2 ≤ ‖u‖ → ‖u‖ < 1 →
      b (sphereMap T (gnomonicChart (quadraticToGnomonic u))) = 0) := by
  let T := stationaryPoleRotation e
  have htransport (w : Sphere (m+3)) (hw : b (sphereMap T w) ≠ 0) :
      ‖(w : Space (m+3))-coordinateJoin (0 : Space (m+2)) 1‖ ≤ 1/4 := by
    have he : T (coordinateJoin (0 : Space (m+2)) 1) = (e : Space (m+3)) := by
      rw [← gnomonicChart_zero_pole]
      exact stationaryPoleRotation_pole e
    calc
      _ = ‖T ((w : Space (m+3))-coordinateJoin (0 : Space (m+2)) 1)‖ := (T.norm_map _).symm
      _ = ‖(sphereMap T w : Space (m+3))-(e : Space (m+3))‖ := by rw [T.map_sub,he]; rfl
      _ ≤ _ := hcap _ hw
  refine ⟨?_,?_,?_⟩
  · intro w hw
    by_contra hb
    exact hw (fixed_cap_mem_north w (htransport w hb))
  · intro x hx
    by_contra hb
    have hc := gnomonic_small_cap_coordinates x (by norm_num : (0 : ℝ) ≤ 1/4)
      (by norm_num : (1/4 : ℝ) ≤ 1/2) (htransport _ hb)
    exact hx (quadraticToGnomonic_image_smallBall x (by linarith))
  · intro u hu hu1
    by_contra hb
    have hc := htransport _ hb
    rw [gnomonicChart_quadraticToGnomonic hu1,
      quadraticSpherePoint_dist_pole (hu1.le.trans (by norm_num))] at hc
    linarith
theorem poleLocalizedAmbient_contDiff {d : ℕ} (e : Sphere d)
    {B : Space d → ℂ} (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (poleLocalizedAmbient e B) :=
  (Complex.ofRealCLM.contDiff.comp (poleCutoff_contDiff e)).mul hB
theorem poleLocalizedAmbient_cap {d : ℕ} (e : Sphere d) (B : Space d → ℂ)
    (w : Sphere d) (hw : poleLocalizedAmbient e B w ≠ 0) :
    ‖(w : Space d)-(e : Space d)‖ ≤ 1/4 := by
  apply (poleCutoff_support e w _).le
  intro hz
  exact hw (by simp only [poleLocalizedAmbient,hz,Complex.ofReal_zero,zero_mul])
theorem poleLocalizedAmbient_coefficient (m j : ℕ) (e : Sphere (m+3))
    (B : Space (m+3) → ℂ) :
    actualStationaryCoefficient m j (poleLocalizedAmbient e B) e =
      actualStationaryCoefficient m j B e := by
  apply actualStationaryCoefficient_local m j e
  have he := (capBump (1/4) (by norm_num) e).eventuallyEq_one
  filter_upwards [he] with x hx
  change capBump (1/4) (by norm_num) e x = (1 : ℝ) at hx
  simp only [poleLocalizedAmbient,poleCutoff,hx,Complex.ofReal_one,one_mul]
theorem poleCutoff_opposite_neg {d : ℕ} (e : Sphere d) (x : Space d) :
    poleCutoff (oppositePole e) (-x) = poleCutoff e x := by
  simp only [poleCutoff,ContDiffBump.apply,capBump,oppositePole_coe]
  have he : ((1/4 : ℝ)/2)⁻¹ • (-x-(-(e : Space d))) =
      -(((1/4 : ℝ)/2)⁻¹ • (x-(e : Space d))) := by module
  rw [he,ContDiffBumpBase.symmetric]
theorem poleLocalized_opposite_oscillation {d : ℕ} (Λ : ℝ) (e : Sphere d)
    (B : Space d → ℂ) :
    sphereOscillation Λ e (fun w => poleLocalizedAmbient (oppositePole e) B w) =
      star (sphereOscillation Λ e
        (fun w => poleLocalizedAmbient e (fun x => star (B (-x))) w)) := by
  have heq : sphereOscillation Λ e (fun w => poleLocalizedAmbient (oppositePole e) B w) =
      sphereOscillation (-Λ) e (fun w => poleLocalizedAmbient e (fun x => B (-x)) w) := by
    rw [sphereOscillation,← sphere_integral_rotation (LinearIsometryEquiv.neg ℝ)]
    unfold sphereOscillation
    apply integral_congr_ae
    filter_upwards with w
    change Complex.exp (Complex.I*(Λ : ℂ)*(inner ℝ (-(w : Space d)) (e : Space d) : ℂ)) *
      ((poleCutoff (oppositePole e) (-(w : Space d)) : ℂ)*B (-(w : Space d))) = _
    rw [poleCutoff_opposite_neg,inner_neg_left]
    have hp : Complex.I*(Λ : ℂ)*((-inner ℝ (w : Space d) (e : Space d) : ℝ) : ℂ) =
        Complex.I*((-Λ : ℝ) : ℂ)*(inner ℝ (w : Space d) (e : Space d) : ℂ) := by
      push_cast
      ring
    rw [hp]
    rfl
  rw [heq,sphereOscillation_neg]
  congr 1
  congr 1
  funext w
  simp [poleLocalizedAmbient]
theorem poleLocalized_quadratic_contDiff (m : ℕ) (e : Sphere (m+3))
    {B : Space (m+3) → ℂ} (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (quadraticAmplitude m
      (fun w => poleLocalizedAmbient e B (sphereMap (stationaryPoleRotation e) w))) := by
  apply quadraticAmplitude_contDiff
  · let T := stationaryPoleRotation e
    have h : ContDiffOn ℝ ∞
        (fun u => poleLocalizedAmbient e B (T (quadraticSpherePoint u)))
        (ball (0 : Space (m+2)) 1) := by
      intro u hu
      have hu1 : ‖u‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hu
      exact ((poleLocalizedAmbient_contDiff e hB).comp
        T.toContinuousLinearMap.contDiff).contDiffAt.comp u
          (quadraticSpherePoint_contDiffAt (hu1.trans (by norm_num))) |>.contDiffWithinAt
    apply h.congr
    intro u hu
    have hu1 : ‖u‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hu
    change poleLocalizedAmbient e B (T (gnomonicChart (quadraticToGnomonic u))) = _
    rw [gnomonicChart_quadraticToGnomonic hu1]
  · exact (rotated_cap_quadratic_support m e (fun w => poleLocalizedAmbient e B w)
      (poleLocalizedAmbient_cap e B)).2.2
theorem poleLocalized_stationary_remainder
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m J : ℕ) (hJ : 1 ≤ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : Sphere (m+3)) (B : Space (m+3) → ℂ),
      ContDiff ℝ ∞ B → ∀ E : ℝ, 0 ≤ E →
      (∀ k ≤ 2*J+(m+2)+1, ∀ u,
        ‖iteratedFDeriv ℝ k (quadraticAmplitude m
          (fun w => poleLocalizedAmbient e B (sphereMap (stationaryPoleRotation e) w))) u‖ ≤ E) →
      ∀ Λ : ℝ, 1 ≤ Λ →
      ‖((Λ ^ (((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ) * Complex.exp (-(Complex.I*(Λ : ℂ))) *
          sphereOscillation Λ e (fun w => poleLocalizedAmbient e B w) -
        ∑ j ∈ Finset.range J, ((Λ ^ (-(j : ℝ)) : ℝ) : ℂ) *
          actualStationaryCoefficient m j B e‖ ≤ C*Λ^(-(J : ℝ))*E := by
  obtain ⟨C,hC,hrem⟩ := quadraticSphereOscillation_remainder hgnomonic hquadratic m J hJ
  refine ⟨C,hC,?_⟩
  intro e B hB E hE hder Λ hΛ
  let b : Sphere (m+3) → ℂ := fun w => poleLocalizedAmbient e B w
  have hb : Measurable b :=
    (poleLocalizedAmbient_contDiff e hB).continuous.measurable.comp
      continuous_subtype_val.measurable
  obtain ⟨hs,hchart,_⟩ := rotated_cap_quadratic_support m e b (poleLocalizedAmbient_cap e B)
  have hr := hrem (fun w => b (sphereMap (stationaryPoleRotation e) w))
    (hb.comp (continuous_sphereMap _).measurable) hs hchart
    (poleLocalized_quadratic_contDiff m e hB) E hE hder Λ hΛ
  have hj (j : ℕ) : quadraticJetCoefficient j (quadraticAmplitude m
      (fun w => b (sphereMap (stationaryPoleRotation e) w))) =
      actualStationaryCoefficient m j B e := by
    rw [← actualStationaryCoefficient_eq m j (poleLocalizedAmbient e B) e,
      poleLocalizedAmbient_coefficient]
  simpa only [sphereOscillation_rotate,hj] using hr
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff Topology
theorem mixed_product_uniform_bound_at {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    {A B : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B) (k : ℕ)
    (hfb : ∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ A)
    (hgb : ∀ j ≤ k, ‖iteratedFDeriv ℝ j g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (fun y => f y*g y) x‖ ≤ 2^k*A*B := by
  apply (norm_iteratedFDeriv_mul_le_at hf hg k).trans
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ)*A*B := by
      apply Finset.sum_le_sum
      intro j hj
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hfb j hjk) (Nat.cast_nonneg _))
        (hgb (k-j) (Nat.sub_le _ _)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hA)
    _ = _ := by
      have hs : (∑ j ∈ Finset.range (k+1), (k.choose j : ℝ)) = (2 : ℝ)^k := by
        simpa only [one_pow,mul_one,one_mul,one_add_one_eq_two] using
          (add_pow (1 : ℝ) 1 k).symm
      rw [← Finset.sum_mul,← Finset.sum_mul,hs]
theorem poleLocalizedAmbient_uniform_budget (d K : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (e : Sphere d) (B : Space d → ℂ),
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ j ≤ K, ∀ w : Sphere d, ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ j ≤ K, ∀ w : Sphere d,
        ‖iteratedFDeriv ℝ j (poleLocalizedAmbient e B) w‖ ≤ A*C*D^K := by
  choose P hP hPb using fun j => capBump_ambient_derivatives d j
  let Q := ∑ j ∈ Finset.range (K+1), P j*4^j
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun j _ =>
    mul_nonneg (hP j) (pow_nonneg (by norm_num) j))
  have hPQ (j : ℕ) (hj : j ≤ K) : P j*4^j ≤ Q := by
    change P j*(4 : ℝ)^j ≤ ∑ i ∈ Finset.range (K+1), P i*4^i
    exact Finset.single_le_sum (fun i _ => mul_nonneg (hP i) (pow_nonneg (by norm_num) i))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  refine ⟨2^K*Q,by positivity,?_⟩
  intro e B hB C D hC hD hb j hj w
  have hCD : 0 ≤ C*D^K := mul_nonneg hC (pow_nonneg (zero_le_one.trans hD) K)
  have hcut (i : ℕ) (hi : i ≤ j) :
      ‖iteratedFDeriv ℝ i (fun x => (poleCutoff e x : ℂ)) w‖ ≤ Q := by
    have hn := Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      ((poleCutoff_contDiff e).contDiffAt (x := (w : Space d)))
      (show (i : ℕ∞ω) ≤ ∞ by exact WithTop.coe_le_coe.mpr le_top)
    change ‖iteratedFDeriv ℝ i (Complex.ofRealLI ∘ poleCutoff e) w‖ ≤ Q
    rw [hn]
    apply (hPb i (1/4) (by norm_num) e w).trans
    simpa only [one_div,inv_inv] using hPQ i (hi.trans hj)
  have hBb (i : ℕ) (hi : i ≤ j) : ‖iteratedFDeriv ℝ i B w‖ ≤ C*D^K :=
    (hb i (hi.trans hj) w).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hD (hi.trans hj)) hC)
  have hh := mixed_product_uniform_bound_at
    ((Complex.ofRealCLM.contDiff.comp (poleCutoff_contDiff e)).contDiffAt)
    hB.contDiffAt hQ hCD j hcut hBb
  apply hh.trans
  calc
    _ ≤ 2^K*Q*(C*D^K) := by gcongr; norm_num
    _ = _ := by ring
theorem quadraticAmplitude_tsupport_half (m : ℕ) (e : Sphere (m+3))
    (B : Space (m+3) → ℂ) :
    tsupport (quadraticAmplitude m
      (fun w => poleLocalizedAmbient e B (sphereMap (stationaryPoleRotation e) w))) ⊆
      closedBall (0 : Space (m+2)) (1/2) := by
  apply closure_minimal _ isClosed_closedBall
  intro u hu
  by_contra hout
  have hlarge : 1/2 < ‖u‖ := by
    simpa only [mem_closedBall,dist_zero_right,not_le] using hout
  by_cases hunit : ‖u‖ < 1
  · have hz := (rotated_cap_quadratic_support m e
      (fun w => poleLocalizedAmbient e B w) (poleLocalizedAmbient_cap e B)).2.2 u hlarge.le hunit
    have hum : u ∈ ball (0 : Space (m+2)) 1 := by
      simpa only [mem_ball,dist_zero_right] using hunit
    exact hu (by simp only [quadraticAmplitude,indicator_of_mem hum,hz,mul_zero])
  · have hum : u ∉ ball (0 : Space (m+2)) 1 := by
      simpa only [mem_ball,dist_zero_right] using hunit
    exact hu (by simp only [quadraticAmplitude,indicator_of_notMem hum])
theorem quadratic_chart_composition_uniform_budget (n K : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (T : Space (n+1) ≃ₗᵢ[ℝ] Space (n+1))
      (B : Space (n+1) → ℂ), ContDiff ℝ ∞ B → ∀ E : ℝ, 0 ≤ E →
      (∀ j ≤ K, ∀ w : Sphere (n+1), ‖iteratedFDeriv ℝ j B w‖ ≤ E) →
      ∀ j ≤ K, ∀ u : Space n, ‖u‖ ≤ 1 →
        ‖iteratedFDeriv ℝ j (fun y => B (T (quadraticSpherePoint y))) u‖ ≤ H*E := by
  obtain ⟨Q,_C,hQ,_hC,hgeometry⟩ := fixed_quadratic_geometry_bounds n 0 K
  let a : ℕ → ℝ := fun j => mixedCompositionBudget (fun _ => Q) j
  have ha (j : ℕ) : 0 ≤ a j := mixedCompositionBudget_nonneg (fun _ => hQ) j
  let H := ∑ j ∈ Finset.range (K+1), a j
  have hH : 0 ≤ H := Finset.sum_nonneg (fun j _ => ha j)
  have haH (j : ℕ) (hj : j ≤ K) : a j ≤ H :=
    Finset.single_le_sum (fun j _ => ha j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  refine ⟨H,hH,?_⟩
  intro T B hB E hE hb j hj u hu
  have hu2 : ‖u‖ < 2 := by linarith
  have hQu := quadraticSpherePoint_contDiffAt hu2
  let f : Space n → Space (n+1) := fun y => T (quadraticSpherePoint y)
  have hf : ContDiffAt ℝ ∞ f u := T.toContinuousLinearMap.contDiff.contDiffAt.comp u hQu
  let w : Sphere (n+1) := ⟨f u,by
    rw [mem_sphere,dist_zero_right]
    exact (T.norm_map _).trans (quadraticSpherePoint_norm hu2.le)⟩
  have hinner (i : ℕ) (_hi : 1 ≤ i) (hij : i ≤ j) :
      ‖iteratedFDeriv ℝ i f u‖ ≤ Q*(1 : ℝ)^i := by
    have he := T.toLinearIsometry.norm_iteratedFDeriv_comp_left hQu
      (show (i : ℕ∞ω) ≤ ∞ by exact WithTop.coe_le_coe.mpr le_top)
    change ‖iteratedFDeriv ℝ i (T.toLinearIsometry ∘ quadraticSpherePoint) u‖ ≤ _
    rw [he,one_pow,mul_one]
    exact (hgeometry i (hij.trans hj) u hu).1
  have hh := mixed_composition_derivative_bound hf hB.contDiffAt hE j
    (fun i hi => hb i (hi.trans hj) w) hinner
  change ‖iteratedFDeriv ℝ j (B ∘ f) u‖ ≤ H*E
  apply hh.trans
  simp only [one_pow,mul_one]
  exact mul_le_mul_of_nonneg_right (haH j hj) hE
theorem pole_quadratic_amplitude_budget (m K : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (e : Sphere (m+3)) (B : Space (m+3) → ℂ),
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ j ≤ K, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ j ≤ K, ∀ u,
        ‖iteratedFDeriv ℝ j (quadraticAmplitude m
          (fun w => poleLocalizedAmbient e B (sphereMap (stationaryPoleRotation e) w))) u‖ ≤
          L*C*D^K := by
  obtain ⟨A,hA,hAb⟩ := poleLocalizedAmbient_uniform_budget (m+3) K
  obtain ⟨H,hH,hHb⟩ := quadratic_chart_composition_uniform_budget (m+2) K
  obtain ⟨_Q,R,_hQ,hR,hgeometry⟩ := fixed_quadratic_geometry_bounds (m+2) m K
  refine ⟨2^K*R*H*A,by positivity,?_⟩
  intro e B hB C D hC hD hder j hj u
  let b := fun w : Sphere (m+3) => poleLocalizedAmbient e B w
  let amp := quadraticAmplitude m (fun w => b (sphereMap (stationaryPoleRotation e) w))
  let T := stationaryPoleRotation e
  let G : Space (m+2) → ℂ := fun y => poleLocalizedAmbient e B (T (quadraticSpherePoint y))
  let F : Space (m+2) → ℂ := fun y => quadraticChartDensity m y * G y
  have hE : 0 ≤ A*C*D^K := by positivity
  have hGb := hHb T (poleLocalizedAmbient e B) (poleLocalizedAmbient_contDiff e hB)
    (A*C*D^K) hE (hAb e B hB C D hC hD hder)
  by_cases hu : ‖u‖ < 1
  · have hu2 : ‖u‖ < 2 := hu.trans (by norm_num)
    have hG : ContDiffAt ℝ ∞ G u :=
      ((poleLocalizedAmbient_contDiff e hB).comp T.toContinuousLinearMap.contDiff).contDiffAt.comp u
        (quadraticSpherePoint_contDiffAt hu2)
    have hbound := mixed_product_uniform_bound_at (quadraticChartDensity_contDiffAt m hu2)
      hG hR (mul_nonneg hH hE) j
      (fun i hi => (hgeometry i (hi.trans hj) u hu.le).2)
      (fun i hi => hGb i (hi.trans hj) u hu.le)
    have he : amp =ᶠ[𝓝 u] F := by
      have hum : u ∈ ball (0 : Space (m+2)) 1 := by simpa only [mem_ball,dist_zero_right] using hu
      filter_upwards [isOpen_ball.mem_nhds hum] with y hy
      have hy1 : ‖y‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hy
      dsimp only [amp,quadraticAmplitude,F,G,b,quadraticChartDensity]
      rw [indicator_of_mem hy]
      change _ * poleLocalizedAmbient e B (T (gnomonicChart (quadraticToGnomonic y))) = _
      rw [gnomonicChart_quadraticToGnomonic hy1]
    change ‖iteratedFDeriv ℝ j amp u‖ ≤ _
    rw [(he.iteratedFDeriv ℝ j).self_of_nhds]
    apply hbound.trans
    calc
      _ ≤ 2^K*R*(H*(A*C*D^K)) := by gcongr; norm_num
      _ = _ := by ring
  · have hn : u ∉ tsupport amp := by
      intro hm
      have hh := quadraticAmplitude_tsupport_half m e B hm
      have huHalf : ‖u‖ ≤ 1/2 := by simpa only [mem_closedBall,dist_zero_right] using hh
      linarith
    have he := (notMem_tsupport_iff_eventuallyEq.mp hn).iteratedFDeriv ℝ j
    have hz : iteratedFDeriv ℝ j amp u = 0 := by simpa using he.self_of_nhds
    change ‖iteratedFDeriv ℝ j amp u‖ ≤ _
    rw [hz,norm_zero]
    positivity
theorem pole_stationary_remainder_of_ambient_bounds
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m J : ℕ) (hJ : 1 ≤ J) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (e : Sphere (m+3)) (B : Space (m+3) → ℂ),
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ j ≤ 2*J+(m+2)+1, ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ Λ : ℝ, 1 ≤ Λ →
      ‖((Λ ^ (((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ) * Complex.exp (-(Complex.I*(Λ : ℂ))) *
          sphereOscillation Λ e (fun w => poleLocalizedAmbient e B w) -
        ∑ j ∈ Finset.range J, ((Λ ^ (-(j : ℝ)) : ℝ) : ℂ) *
          actualStationaryCoefficient m j B e‖ ≤
        A*Λ^(-(J : ℝ))*C*D^(2*J+(m+2)+1) := by
  obtain ⟨A,hA,hrem⟩ := poleLocalized_stationary_remainder hgnomonic hquadratic m J hJ
  obtain ⟨L,hL,hbudget⟩ := pole_quadratic_amplitude_budget m (2*J+(m+2)+1)
  refine ⟨A*L,by positivity,?_⟩
  intro e B hB C D hC hD hder Λ hΛ
  have hh := hrem e B hB (L*C*D^(2*J+(m+2)+1)) (by positivity)
    (hbudget e B hB C D hC hD hder) Λ hΛ
  exact hh.trans_eq (by ring)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem iteratedFDeriv_comp_clm_at (L : E →L[ℝ] F) {f : F → ℂ} {x : E}
    (hf : ContDiffAt ℝ ∞ f (L x)) (k : ℕ) :
    iteratedFDeriv ℝ k (f ∘ L) x =
      (iteratedFDeriv ℝ k f (L x)).compContinuousLinearMap (fun _ => L) := by
  obtain ⟨U,hU,hx,hfU⟩ := hf.contDiffOn' (WithTop.coe_le_coe.mpr le_top : (k : ℕ∞ω) ≤ ∞) (by simp)
  have hfu : ContDiffOn ℝ k f U := by simpa using hfU
  have hp : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right hfu hU.uniqueDiffOn hp.uniqueDiffOn hx le_rfl
  rw [iteratedFDerivWithin_of_isOpen k hp hx,
    iteratedFDerivWithin_of_isOpen k hU hx] at he
  exact he
theorem directionalLaplacian_contDiffAt {n : ℕ} (v : Fin n → E) {f : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (directionalLaplacian v f) x := by
  have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ f)) x := h₁.fderiv_right (by simp)
  exact (directionalLaplacianTrace v).contDiff.contDiffAt.comp x hd
theorem directionalLaplacian_derivative_bound_at {n : ℕ} (v : Fin n → E)
    (hv : ∀ i, ‖v i‖ ≤ 1) {f : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (directionalLaplacian v f) x‖ ≤
      (n : ℝ) * ‖iteratedFDeriv ℝ (k+2) f x‖ := by
  have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ f)) x := h₁.fderiv_right (by simp)
  change ‖iteratedFDeriv ℝ k
    ((directionalLaplacianTrace v) ∘ (fderiv ℝ (fderiv ℝ f))) x‖ ≤ _
  rw [(directionalLaplacianTrace v).iteratedFDeriv_comp_left hd (by first | simp | exact WithTop.coe_le_coe.mpr le_top | exact le_top)]
  have h := (directionalLaplacianTrace v).norm_compContinuousMultilinearMap_le
    (iteratedFDeriv ℝ k (fderiv ℝ (fderiv ℝ f)) x)
  rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv] at h
  exact h.trans (mul_le_mul_of_nonneg_right (directionalLaplacianTrace_norm_le v hv)
    (norm_nonneg _))
theorem iteratedDirectionalLaplacian_contDiffAt {n : ℕ} (v : Fin n → E)
    {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ ∞ f x) (j : ℕ) :
    ContDiffAt ℝ ∞ ((directionalLaplacian v)^[j] f) x := by
  induction j with
  | zero => exact hf
  | succ j hj =>
      rw [Function.iterate_succ_apply']
      exact directionalLaplacian_contDiffAt v hj
theorem iteratedDirectionalLaplacian_derivative_bound_at {n : ℕ} (v : Fin n → E)
    (hv : ∀ i, ‖v i‖ ≤ 1) {f : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (j k : ℕ) :
    ‖iteratedFDeriv ℝ k ((directionalLaplacian v)^[j] f) x‖ ≤
      (n : ℝ)^j * ‖iteratedFDeriv ℝ (k+2*j) f x‖ := by
  induction j generalizing k with
  | zero => simp
  | succ j hj =>
      rw [Function.iterate_succ_apply']
      have h₁ := directionalLaplacian_derivative_bound_at v hv
        (iteratedDirectionalLaplacian_contDiffAt v hf j) k
      have h₂ := mul_le_mul_of_nonneg_left (hj (k+2)) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
      apply (h₁.trans h₂).trans_eq
      rw [show k+2+2*j = k+2*(j+1) by omega, pow_succ]
      ring
section Parameters
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
theorem directionalLaplacian_vertical_at {n : ℕ} {F : P × Space n → ℂ}
    {p : P} {x : Space n} (hF : ContDiffAt ℝ ∞ F (p,x)) :
    directionalLaplacian (verticalDirections n) F (p,x) =
      Laplacian.laplacian (fun y => F (p,y)) x := by
  let g : P × Space n → ℂ := fun z => F ((p,0)+z)
  have hg : ContDiffAt ℝ ∞ g ((0 : P),x) := by
    have hc : ContDiffAt ℝ ∞ (fun z : P × Space n => (p,0)+z) ((0 : P),x) :=
      contDiffAt_const.add contDiffAt_id
    have hFx : ContDiffAt ℝ ∞ F ((p,0)+((0 : P),x)) := by simpa using hF
    have h := hFx.comp ((0 : P),x) hc
    simpa only [Function.comp_def, g] using h
  have hd := iteratedFDeriv_comp_clm_at (ContinuousLinearMap.inr ℝ P (Space n)) hg 2
  have heq : g ∘ ContinuousLinearMap.inr ℝ P (Space n) = fun y => F (p,y) := by
    funext y
    simp [g]
  rw [heq] at hd
  have hshift : iteratedFDeriv ℝ 2 g (0,x) = iteratedFDeriv ℝ 2 F (p,x) := by
    simpa only [g, Prod.mk_add_mk, add_zero, zero_add] using
      (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := F) 2 (p,0) (0,x))
  change iteratedFDeriv ℝ 2 (fun y => F (p,y)) x =
    (iteratedFDeriv ℝ 2 g (0,x)).compContinuousLinearMap
      (fun _ => ContinuousLinearMap.inr ℝ P (Space n)) at hd
  rw [hshift] at hd
  rw [directionalLaplacian, directionalLaplacianTrace_apply,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin n) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [hd, ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_two_apply]
  rfl
theorem iteratedDirectionalLaplacian_vertical_on {n : ℕ} {F : P × Space n → ℂ}
    {U : Set (P × Space n)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (j : ℕ) {p : P} {x : Space n} (hx : (p,x) ∈ U) :
    ((directionalLaplacian (verticalDirections n))^[j] F) (p,x) =
      ((Laplacian.laplacian : (Space n → ℂ) → (Space n → ℂ))^[j]
        (fun y => F (p,y))) x := by
  induction j generalizing p x with
  | zero => rfl
  | succ j hj =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [directionalLaplacian_vertical_at
        (iteratedDirectionalLaplacian_contDiffAt _ ((hF _ hx).contDiffAt (hU.mem_nhds hx)) j)]
      have ht : Filter.Tendsto (fun y : Space n => (p,y)) (𝓝 x) (𝓝 (p,x)) :=
        continuous_const.continuousAt.prodMk continuous_id.continuousAt
      have he : (fun y => ((directionalLaplacian (verticalDirections n))^[j] F) (p,y))
          =ᶠ[𝓝 x] ((Laplacian.laplacian : (Space n → ℂ) → (Space n → ℂ))^[j]
            (fun y => F (p,y))) := by
        filter_upwards [ht (hU.mem_nhds hx)] with y hy
        exact hj hy
      exact (InnerProductSpace.laplacian_congr_nhds he).self_of_nhds
theorem partialIteratedLaplacian_derivative_bound_on {n : ℕ} {F : P × Space n → ℂ}
    {U : Set (P × Space n)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (j k : ℕ) {z : P × Space n} (hz : z ∈ U) :
    ‖iteratedFDeriv ℝ k (fun q : P × Space n =>
      ((Laplacian.laplacian : (Space n → ℂ) → (Space n → ℂ))^[j]
        (fun y => F (q.1,y))) q.2) z‖ ≤
      (n : ℝ)^j * ‖iteratedFDeriv ℝ (k+2*j) F z‖ := by
  have he : (fun q : P × Space n =>
      ((Laplacian.laplacian : (Space n → ℂ) → (Space n → ℂ))^[j]
        (fun y => F (q.1,y))) q.2) =ᶠ[𝓝 z]
      (directionalLaplacian (verticalDirections n))^[j] F := by
    filter_upwards [hU.mem_nhds hz] with q hq
    exact (iteratedDirectionalLaplacian_vertical_on hU hF j hq).symm
  rw [(he.iteratedFDeriv ℝ k).self_of_nhds]
  exact iteratedDirectionalLaplacian_derivative_bound_at _ verticalDirections_norm
    ((hF z hz).contDiffAt (hU.mem_nhds hz)) j k
theorem quadraticJetCoefficient_derivative_bound_on {n : ℕ} {F : P × Space n → ℂ}
    {U : Set (P × Space n)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (j k : ℕ) {p : P} (hp : (p,0) ∈ U) :
    ‖iteratedFDeriv ℝ k (fun q : P => quadraticJetCoefficient j (fun y => F (q,y))) p‖ ≤
      ‖sphereStationaryConstant n / ((2*Complex.I)^j * (j.factorial : ℂ))‖ *
        (n : ℝ)^j * ‖iteratedFDeriv ℝ (k+2*j) F (p,0)‖ := by
  let g : P × Space n → ℂ := fun z =>
    ((Laplacian.laplacian : (Space n → ℂ) → (Space n → ℂ))^[j]
      (fun y => F (z.1,y))) z.2
  let c : ℂ := sphereStationaryConstant n / ((2*Complex.I)^j * (j.factorial : ℂ))
  let L : P →L[ℝ] P × Space n := ContinuousLinearMap.inl ℝ P (Space n)
  have hg : ContDiffAt ℝ ∞ g (p,0) :=
    partialIteratedLaplacian_contDiffAt ((hF _ hp).contDiffAt (hU.mem_nhds hp)) j
  have hgc : ContDiffAt ℝ ∞ (g ∘ L) p := hg.comp p L.contDiff.contDiffAt
  have he : (fun q : P => quadraticJetCoefficient j (fun y => F (q,y))) =
      c • (g ∘ L) := by
    funext q
    rfl
  rw [he, iteratedFDeriv_const_smul_apply (hgc.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top | exact le_top)), norm_smul]
  have hsmall : ‖iteratedFDeriv ℝ k (g ∘ L) p‖ ≤ ‖iteratedFDeriv ℝ k g (p,0)‖ := by
    rw [iteratedFDeriv_comp_clm_at L hg k]
    have h := (iteratedFDeriv ℝ k g (p,0)).norm_compContinuousLinearMap_le
      (fun _ : Fin k => L)
    have hnorm : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inl_le_one ℝ P (Space n)
    have hp : (∏ _i : Fin k, ‖L‖) ≤ (1 : ℝ) := by
      simpa using pow_le_pow_left₀ (norm_nonneg L) hnorm k
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left hp (norm_nonneg _))
  calc
    _ ≤ ‖c‖ * ‖iteratedFDeriv ℝ k g (p,0)‖ :=
      mul_le_mul_of_nonneg_left hsmall (norm_nonneg c)
    _ ≤ ‖c‖ * ((n : ℝ)^j * ‖iteratedFDeriv ℝ (k+2*j) F (p,0)‖) :=
      mul_le_mul_of_nonneg_left (partialIteratedLaplacian_derivative_bound_on hU hF j k hp)
        (norm_nonneg c)
    _ = _ := by dsimp [c]; ring
end Parameters
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff Topology
theorem stationaryPatchMask_one (m : ℕ) (x : Space (m+3))
    (hx : ‖x-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8) :
    stationaryPatchMask m x = 1 := poleCutoff_one _ x hx
theorem stationary_patch_ne_antipode (m : ℕ) {x : Space (m+3)}
    (hx : ‖x-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/4) :
    (gnomonicChart (0 : Space (m+2)) : Space (m+3))+x ≠ 0 := by
  intro he
  have hx' : x = -(gnomonicChart (0 : Space (m+2)) : Space (m+3)) := by
    apply eq_neg_iff_add_eq_zero.mpr
    simpa only [add_comm] using he
  rw [hx',norm_sub_rev,sub_neg_eq_add,← two_smul ℝ,norm_smul,sphere_norm] at hx
  norm_num at hx
theorem stationaryPatchMask_support (m : ℕ) :
    tsupport (stationaryPatchMask m) =
      closedBall (gnomonicChart (0 : Space (m+2)) : Space (m+3)) (1/4) :=
  (capBump (1/4) (by norm_num) (gnomonicChart (0 : Space (m+2)))).tsupport_eq
theorem maskedStationaryCoefficient_contDiff (m j : ℕ) {B : Space (m+3) → ℂ}
    (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (maskedStationaryCoefficient m j B) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport (stationaryPatchMask m)
  · have hnear : ‖x-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/4 := by
      simpa only [stationaryPatchMask_support,mem_closedBall,dist_eq_norm] using hx
    exact ((Complex.ofRealCLM.contDiff.comp (stationaryPatchMask_contDiff m)).contDiffAt).mul
      (actualStationaryCoefficient_contDiffAt m j hB (stationary_patch_ne_antipode m hnear))
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    change stationaryPatchMask m y = (0 : ℝ) at hy
    simp only [maskedStationaryCoefficient,hy,Complex.ofReal_zero,zero_mul]
theorem quadraticJetCoefficient_zero_amplitude (n j : ℕ) :
    quadraticJetCoefficient j (fun _ : Space n => (0 : ℂ)) = 0 := by
  have hz : (Laplacian.laplacian : (Space n → ℂ) → (Space n → ℂ)) (fun _ => 0) =
      (fun _ => 0) := InnerProductSpace.laplacian_const
  simp only [quadraticJetCoefficient,Function.iterate_fixed hz,mul_zero]
theorem actualStationaryCoefficient_zero_amplitude (m j : ℕ) (x : Space (m+3)) :
    actualStationaryCoefficient m j (fun _ => 0) x = 0 := by
  have he : (fun u => unmaskedStationaryAmplitude m (fun _ => 0) (x,u)) =
      (fun _ : Space (m+2) => (0 : ℂ)) := by
    funext u
    simp only [unmaskedStationaryAmplitude,mul_zero]
  change quadraticJetCoefficient j _ = 0
  rw [he]
  exact quadraticJetCoefficient_zero_amplitude _ _
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff RealInnerProductSpace
theorem poleRotationFormula_eq_reflection {n : ℕ} (p e x : Space n) :
    poleRotationFormula p e x = (ℝ ∙ (p+e)).reflection x := by
  rw [Submodule.reflection_singleton_apply]
  simp [poleRotationFormula, two_smul, two_mul, add_div, add_smul]
theorem poleRotationFormula_norm {n : ℕ} (p e x : Space n) :
    ‖poleRotationFormula p e x‖ = ‖x‖ := by
  rw [poleRotationFormula_eq_reflection]
  exact (ℝ ∙ (p+e)).reflection.norm_map x
theorem jointStationaryRegion_isOpen (m : ℕ) : IsOpen (jointStationaryRegion m) := by
  exact (isOpen_ne_fun (continuous_const.add continuous_fst) continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)
theorem jointStationaryCompact_isCompact (m : ℕ) : IsCompact (jointStationaryCompact m) :=
  (isCompact_closedBall (gnomonicChart (0 : Space (m+2)) : Space (m+3)) (1/4)).prod
    (isCompact_closedBall (0 : Space (m+2)) 1)
theorem jointStationaryCompact_subset (m : ℕ) :
    jointStationaryCompact m ⊆ jointStationaryRegion m := by
  intro z hz
  have he : ‖z.1-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/4 := by
    simpa only [mem_closedBall,dist_eq_norm] using hz.1
  have hu : ‖z.2‖ ≤ 1 := by
    simpa only [mem_closedBall,dist_zero_right] using hz.2
  exact ⟨stationary_patch_ne_antipode m he,by linarith⟩
theorem jointStationaryChart_norm (m : ℕ)
    (z : Space (m+3) × Space (m+2)) (hz : ‖z.2‖ ≤ 2) :
    ‖jointStationaryChart m z‖ = 1 := by
  rw [jointStationaryChart,poleRotationFormula_norm]
  exact quadraticSpherePoint_norm hz
theorem unmaskedStationaryAmplitude_contDiffAt_region (m : ℕ)
    {B : Space (m+3) → ℂ} (hB : ContDiff ℝ ∞ B)
    {z : Space (m+3) × Space (m+2)} (hz : z ∈ jointStationaryRegion m) :
    ContDiffAt ℝ ∞ (unmaskedStationaryAmplitude m B) z := by
  exact ((quadraticChartDensity_contDiffAt m hz.2).comp z contDiffAt_snd).mul
    (hB.contDiffAt.comp z (jointStationaryChart_contDiffAt m hz))
theorem joint_stationary_geometry_bounds (m K : ℕ) :
    ∃ Q R : ℝ, 0 ≤ Q ∧ 0 ≤ R ∧ ∀ j ≤ K, ∀ z ∈ jointStationaryCompact m,
      ‖iteratedFDeriv ℝ j (jointStationaryChart m) z‖ ≤ Q ∧
      ‖iteratedFDeriv ℝ j (fun z : Space (m+3) × Space (m+2) =>
        quadraticChartDensity m z.2) z‖ ≤ R := by
  obtain ⟨Q,hQ,hQb⟩ := compact_iteratedFDeriv_bound_at (jointStationaryCompact_isCompact m)
    (fun z hz => jointStationaryChart_contDiffAt m (jointStationaryCompact_subset m hz)) K
  obtain ⟨R,hR,hRb⟩ := compact_iteratedFDeriv_bound_at (jointStationaryCompact_isCompact m)
    (fun z hz => (quadraticChartDensity_contDiffAt m
      (jointStationaryCompact_subset m hz).2).comp z contDiffAt_snd) K
  exact ⟨Q,R,hQ,hR,fun j hj z hz => ⟨hQb j hj z hz,hRb j hj z hz⟩⟩
theorem joint_stationary_amplitude_budget (m K : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ B : Space (m+3) → ℂ,
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ j ≤ K, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ j ≤ K, ∀ z ∈ jointStationaryCompact m,
        ‖iteratedFDeriv ℝ j (unmaskedStationaryAmplitude m B) z‖ ≤ A*C*D^K := by
  obtain ⟨Q,R,hQ,hR,hgeometry⟩ := joint_stationary_geometry_bounds m K
  let a : ℕ → ℝ := fun j => mixedCompositionBudget (fun _ => Q) j
  have ha (j : ℕ) : 0 ≤ a j := mixedCompositionBudget_nonneg (fun _ => hQ) j
  let H := ∑ j ∈ Finset.range (K+1), a j
  have hH : 0 ≤ H := Finset.sum_nonneg (fun j _ => ha j)
  have haH (j : ℕ) (hj : j ≤ K) : a j ≤ H :=
    Finset.single_le_sum (fun j _ => ha j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  refine ⟨2^K*R*H,by positivity,?_⟩
  intro B hB C D hC hD hb j hj z hz
  have hzU := jointStationaryCompact_subset m hz
  have hCE : 0 ≤ C*D^K := mul_nonneg hC (pow_nonneg (zero_le_one.trans hD) K)
  let w : Sphere (m+3) := ⟨jointStationaryChart m z,by
    rw [mem_sphere,dist_zero_right]
    exact jointStationaryChart_norm m z hzU.2.le⟩
  have hcomp (i : ℕ) (hi : i ≤ j) :
      ‖iteratedFDeriv ℝ i (B ∘ jointStationaryChart m) z‖ ≤ H*(C*D^K) := by
    have hh := mixed_composition_derivative_bound (B := fun _ => Q) (D := 1)
      (jointStationaryChart_contDiffAt m hzU)
      hB.contDiffAt hCE i
      (fun l hl => (hb l ((hl.trans hi).trans hj) w).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD ((hl.trans hi).trans hj)) hC))
      (fun l _ hl => by simpa only [one_pow,mul_one] using
        (hgeometry l ((hl.trans hi).trans hj) z hz).1)
    exact hh.trans (by
      simp only [one_pow,mul_one]
      exact mul_le_mul_of_nonneg_right (haH i (hi.trans hj)) hCE)
  have hh := mixed_product_uniform_bound_at
    ((quadraticChartDensity_contDiffAt m hzU.2).comp z contDiffAt_snd)
    (hB.contDiffAt.comp z (jointStationaryChart_contDiffAt m hzU))
    hR (mul_nonneg hH hCE) j
    (fun i hi => (hgeometry i (hi.trans hj) z hz).2) hcomp
  change ‖iteratedFDeriv ℝ j (fun z => quadraticChartDensity m z.2 *
    (B ∘ jointStationaryChart m) z) z‖ ≤ _
  apply hh.trans
  calc
    _ ≤ 2^K*R*(H*(C*D^K)) := by gcongr; norm_num
    _ = _ := by ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff Topology
theorem stationarySafePoint_near {n : ℕ} (c x : Space n) (hx : ‖x-c‖ ≤ 1/2) :
    stationarySafePoint c x = x := by
  have hb : stationaryExtensionBump c x = 1 :=
    (stationaryExtensionBump c).one_of_mem_closedBall (by
      simpa only [mem_closedBall,dist_eq_norm,stationaryExtensionBump] using hx)
  simp only [stationarySafePoint,hb,one_smul,add_sub_cancel]
theorem safeStationaryChart_zero (m : ℕ) (e : Sphere (m+3))
    (he : ‖(e : Space (m+3))-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/2) :
    safeStationaryChart m (e,0) = (e : Space (m+3)) := by
  have hu : ‖(0 : Space (m+2))-0‖ ≤ (1 : ℝ)/2 := by norm_num
  have hq : quadraticSpherePoint (0 : Space (m+2)) =
      (gnomonicChart (0 : Space (m+2)) : Space (m+3)) := by
    simpa [quadraticToGnomonic] using
      (gnomonicChart_quadraticToGnomonic (u := (0 : Space (m+2))) (by simp)).symm
  simp only [safeStationaryChart,jointStationaryChart,stationarySafePoint_near _ _ he,
    stationarySafePoint_near _ _ hu,hq,← stationaryPoleRotation_apply,stationaryPoleRotation_pole]
theorem maskedStationaryCoefficient_safe (m j : ℕ) (B : Space (m+3) → ℂ)
    (e : Space (m+3)) :
    maskedStationaryCoefficient m j B e = (stationaryPatchMask m e : ℂ)*
      quadraticJetCoefficient j (fun u => safeStationaryDensity m u*B (safeStationaryChart m (e,u))) := by
  by_cases he : stationaryPatchMask m e = 0
  · simp only [maskedStationaryCoefficient,he,Complex.ofReal_zero,zero_mul]
  · have hep : ‖e-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/2 := by
      exact (poleCutoff_support _ _ he).le.trans (by norm_num)
    unfold maskedStationaryCoefficient actualStationaryCoefficient
    congr 1
    apply quadraticJetCoefficient_congr
    filter_upwards [isOpen_ball.mem_nhds (show (0 : Space (m+2)) ∈ ball 0 (1/2) by
      simp only [mem_ball,dist_self]; norm_num)] with u hu
    have hu' : ‖u-(0 : Space (m+2))‖ ≤ 1/2 := by
      exact (mem_ball_iff_norm.mp hu).le
    simp only [safeStationaryDensity,safeStationaryChart,jointStationaryChart,
      stationarySafePoint_near _ e hep,stationarySafePoint_near _ u hu',
      unmaskedStationaryAmplitude,quadraticChartDensity]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
theorem localInverseAmplitude_contDiff (m : ℕ) {B : Space (m+3) → ℂ}
    (hB : ContDiff ℝ ∞ B) (j : ℕ) : ContDiff ℝ ∞ (localInverseAmplitude m B j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      simp only [localInverseAmplitude]
      exact (contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp (stationaryPatchMask_contDiff m))).mul hB
    | succ j =>
      rw [localInverseAmplitude]
      apply contDiff_const.mul
      exact ContDiff.sum (fun h _ => maskedStationaryCoefficient_contDiff m (h+1)
        (ih (j-h) (by omega)))
theorem localInverseAmplitude_zero_of_mask_zero (m j : ℕ) (B : Space (m+3) → ℂ)
    (x : Space (m+3)) (hx : stationaryPatchMask m x = 0) :
    localInverseAmplitude m B j x = 0 := by
  cases j with
  | zero => simp only [localInverseAmplitude,hx,Complex.ofReal_zero,mul_zero,zero_mul]
  | succ j =>
    simp only [localInverseAmplitude,maskedStationaryCoefficient,hx,Complex.ofReal_zero,
      zero_mul,Finset.sum_const_zero,mul_zero]
theorem localInverseAmplitude_tsupport (m j : ℕ) (B : Space (m+3) → ℂ) :
    tsupport (localInverseAmplitude m B j) ⊆ tsupport (stationaryPatchMask m) := by
  apply closure_mono
  intro x hx hzero
  exact hx (localInverseAmplitude_zero_of_mask_zero m j B x hzero)
theorem localInverseAmplitude_cancellation (m k : ℕ) (B : Space (m+3) → ℂ)
    (e : Sphere (m+3)) (he : stationaryPatchMask m e = 1) :
    (∑ h ∈ Finset.range (k+1), actualStationaryCoefficient m h
      (localInverseAmplitude m B (k-h)) e) = if k = 0 then B e else 0 := by
  have hc := sphereStationaryConstant_ne_zero (m+2)
  cases k with
  | zero =>
    simp only [Nat.zero_add,Finset.sum_range_one,Nat.sub_self,
      actualStationaryCoefficient_zero,localInverseAmplitude,he,
      Complex.ofReal_one,mul_one,↓reduceIte]
    rw [← mul_assoc,mul_inv_cancel₀ hc,one_mul]
  | succ k =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,actualStationaryCoefficient_zero,
      localInverseAmplitude,maskedStationaryCoefficient,he,Complex.ofReal_one,
      one_mul,Nat.succ_ne_zero,↓reduceIte]
    rw [← mul_assoc,mul_neg,mul_inv_cancel₀ hc,neg_one_mul]
    exact add_neg_cancel _
theorem localInverseAmplitude_cancellation_reverse (m k : ℕ) (B : Space (m+3) → ℂ)
    (e : Sphere (m+3)) (he : stationaryPatchMask m e = 1) :
    (∑ h ∈ Finset.range (k+1), actualStationaryCoefficient m (k-h)
      (localInverseAmplitude m B h) e) = if k = 0 then B e else 0 := by
  rw [← localInverseAmplitude_cancellation m k B e he,
    ← Finset.sum_range_reflect (fun h => actualStationaryCoefficient m h
      (localInverseAmplitude m B (k-h)) e) (k+1)]
  apply Finset.sum_congr rfl
  intro h hh
  have hh' : h ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hh)
  simp [Nat.sub_sub_self hh']
theorem localInverseAmplitude_triangle (m J : ℕ) (B : Space (m+3) → ℂ)
    (e : Sphere (m+3)) (he : stationaryPatchMask m e = 1) (t : ℂ) :
    (∑ j ∈ Finset.range (J+1), t^j *
      ∑ h ∈ Finset.range (J+1-j), t^h * actualStationaryCoefficient m h
        (localInverseAmplitude m B j) e) = B e := by
  have hid : (∑ j ∈ Finset.range (J+1), ∑ h ∈ Finset.range (J+1-j),
      t^(j+h)*actualStationaryCoefficient m h (localInverseAmplitude m B j) e) = B e := by
    rw [← Finset.sum_range_diag_flip]
    have hh : ∀ k ∈ Finset.range (J+1),
        (∑ j ∈ Finset.range (k+1), t^(j+(k-j))*
          actualStationaryCoefficient m (k-j) (localInverseAmplitude m B j) e) =
            t^k*(if k = 0 then B e else 0) := by
      intro k _
      rw [← localInverseAmplitude_cancellation_reverse m k B e he,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [Nat.add_sub_of_le hj']
    rw [Finset.sum_congr rfl hh]
    simp
  rw [← hid]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [pow_add,mul_assoc]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem stationary_remainder_ratio (J d : ℕ) (A Λ : ℝ) :
    (Λ⁻¹)^J * A^(2*J+d+2) = (A^2/Λ)^J * A^(d+2) := by
  rw [show 2*J+d+2 = 2*J+(d+2) by omega, pow_add, pow_mul, div_pow, div_eq_mul_inv]
  ring
theorem stationary_remainder_scale (J d : ℕ) {R A Λ κ : ℝ}
    (hR : 1 ≤ R) (hA : 0 ≤ A) (hΛ : 0 < Λ) (hupper : A ≤ R^2)
    (hratio : A^2/Λ ≤ R^(-κ)) :
    (Λ⁻¹)^J * A^(2*J+d+2) ≤ R^(-κ*(J:ℝ)+2*(d+2)) := by
  have hRp : 0 < R := zero_lt_one.trans_le hR
  rw [stationary_remainder_ratio]
  calc
    _ ≤ (R^(-κ))^J * (R^2)^(d+2) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hratio J)
        (pow_le_pow_left₀ hA hupper (d+2)) (by positivity) (by positivity)
    _ = R^(-κ*(J:ℝ)+2*(d+2)) := by
      rw [← Real.rpow_mul_natCast hRp.le, ← pow_mul,
        ← Real.rpow_natCast, ← Real.rpow_add hRp]
      congr 1
      push_cast
      ring
theorem exists_stationary_remainder_order (d : ℕ) {κ T : ℝ} (hκ : 0 < κ) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ R A Λ : ℝ,
      1 ≤ R → 0 ≤ A → 0 < Λ → A ≤ R^2 → A^2/Λ ≤ R^(-κ) →
      (Λ⁻¹)^J * A^(2*J+d+2) ≤ R^(-T) := by
  obtain ⟨J,hJ⟩ := exists_nat_gt ((T+2*(d+2))/κ)
  refine ⟨J+1,by omega,?_⟩
  intro R A Λ hR hA hΛ hupper hratio
  apply (stationary_remainder_scale (J+1) d hR hA hΛ hupper hratio).trans
  apply Real.rpow_le_rpow_of_exponent_le hR
  have hJ' : T+2*(d+2) < (J:ℝ)*κ := (div_lt_iff₀ hκ).mp hJ
  push_cast
  nlinarith
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
theorem normalizedEndpoint_ne_zero {d : ℕ} (a : ℝ)
    (b : Space d → Sphere d → ℂ) (x : Space d) (w : Sphere d)
    (h : normalizedEndpoint a b x w ≠ 0) : b x w ≠ 0 :=
  (mul_ne_zero_iff.mp h).2
theorem ChartSymbolControl.normalized {n K : ℕ}
    {b : Space (n+2) → Sphere (n+2) → ℂ} {B D a : ℝ}
    (h : ChartSymbolControl K b B D) (ha : 0 < a) (hBa : B ≤ a) (hD : 0 ≤ D) :
    ChartSymbolControl K (normalizedEndpoint a b) 1 D := by
  have hn : ‖(a⁻¹ : ℝ)‖ = a⁻¹ := Real.norm_of_nonneg (inv_nonneg.mpr ha.le)
  refine ⟨measurable_const.mul h.measurable,?_,?_,?_⟩
  · intro x w
    simp only [normalizedEndpoint,norm_mul,Complex.norm_real,hn]
    exact (mul_le_mul_of_nonneg_left ((h.bound x w).trans hBa)
      (inv_nonneg.mpr ha.le)).trans_eq (inv_mul_cancel₀ ha.ne')
  · intro x e y
    exact contDiff_const.mul (h.smooth x e y)
  · intro e k hk x y hy u hu
    change ‖iteratedDeriv k (fun v => (a⁻¹ : ℝ)*rotatedChartAmplitude e (b x) y v) u‖ ≤ _
    rw [iteratedDeriv_const_mul _ ((h.smooth x e y).of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top | exact le_top)).contDiffAt,
      norm_mul,Complex.norm_real,hn]
    calc
      _ ≤ a⁻¹*(B*D^k) := mul_le_mul_of_nonneg_left
        (h.derivative e k hk x y hy u hu) (inv_nonneg.mpr ha.le)
      _ ≤ a⁻¹*(a*D^k) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hBa (pow_nonneg hD _)) (inv_nonneg.mpr ha.le)
      _ = 1*D^k := by rw [← mul_assoc,inv_mul_cancel₀ ha.ne']
theorem stationary_normalized_coefficient_le {p q j : ℕ} (hpq : p+q ≤ 2*j)
    {Λ D : ℝ} (hΛ : 0 < Λ) (hD : 1 ≤ D) (h : ℝ) :
    Λ^h*(Λ^j)⁻¹*D^(p+q) ≤ Λ^h*(D^2/Λ)^j := by
  calc
    _ ≤ Λ^h*(Λ^j)⁻¹*D^(2*j) := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hD hpq) (by positivity)
    _ = _ := by rw [div_pow,div_eq_mul_inv,pow_mul]; ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ComplexConjugate
variable {d : ℕ}
theorem spatial_endpoint_pair (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (M P s : ℝ) (ξ : Space d)
    (b c : Space d → Sphere d → ℂ) (r : ℝ) (w : Sphere d) :
    endpointTransform μ M (fun x w => spatialFourierPhase s ξ x*b x w) r w *
      star (endpointTransform ν P (fun x w => spatialFourierPhase s ξ x*c x w) r w) =
    (M⁻¹*P⁻¹) • ∫ z : Space d × Space d,
      spatialPairPhase s ξ z *
        (Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
          (b z.1 w*star (c z.2 w))) ∂μ.prod ν := by
  rw [endpointTransform_mul_star]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp only [star_mul,spatialPairPhase,starRingEnd_apply]
  ring
theorem spatial_inverse_endpoint_separation
    (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) (j : ℕ) {s : ℝ} (hs : 0 < s)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s ∧ dist z.1 z.2/s ≤ L)
    (M P : ℝ) (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B)
    (hcC : ∀ x w, ‖c x w‖ ≤ C) (r : ℝ) (w : Sphere d) :
    (M⁻¹*P⁻¹) • ∫ z : Space d × Space d,
      (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
        (Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
          (b z.1 w*star (c z.2 w))) ∂μ.prod ν =
    ∫ ξ, spatialFourierCoeff (d := d) δ L hδ hL j ξ *
      (endpointTransform μ M (fun x w => spatialFourierPhase s ξ x*b x w) r w *
        star (endpointTransform ν P (fun x w => spatialFourierPhase s ξ x*c x w) r w)) := by
  let A : Space d × Space d → ℂ := fun z =>
    Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
      (b z.1 w*star (c z.2 w))
  have hA : Measurable A := by
    apply Measurable.mul
    · fun_prop
    · exact (hb.comp (measurable_fst.prodMk measurable_const)).mul
        (Complex.continuous_conj.measurable.comp (hc.comp (measurable_snd.prodMk measurable_const)))
  have hbound : ∀ z, ‖A z‖ ≤ B*C := by
    intro z
    have hphase : ‖Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))‖ = 1 := by
      simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
    simp only [A,norm_mul,norm_star,hphase,one_mul]
    exact mul_le_mul (hbB _ _) (hcC _ _) (norm_nonneg _) hB
  change (M⁻¹*P⁻¹) • (∫ z, (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ)*A z ∂μ.prod ν) = _
  rw [spatialInverseDistance_integral_separation δ L hδ hL j hs (μ.prod ν) hsep A hA hbound,
    ← integral_smul]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [spatial_endpoint_pair]
  simp only [Complex.real_smul]
  ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem norm_integral_weighted_sq_le {X : Type} [MeasurableSpace X]
    (μ : Measure X) (c F : X → ℂ) (hcm : Measurable c) (hc : Integrable c μ)
    (hF : Measurable F) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, ‖F x‖ ≤ B) :
    ‖∫ x, c x*F x ∂μ‖^2 ≤
      (∫ x, ‖c x‖ ∂μ) * ∫ x, ‖c x‖*‖F x‖^2 ∂μ := by
  let τ := μ.withDensity (fun x => ENNReal.ofReal ‖c x‖)
  let : IsFiniteMeasure τ := isFiniteMeasure_withDensity_ofReal hc.norm.2
  have hchange (g : X → ℝ) : (∫ x, g x ∂τ) = ∫ x, ‖c x‖*g x ∂μ := by
    change (∫ x, g x ∂μ.withDensity (fun x => ENNReal.ofReal ‖c x‖)) = _
    rw [integral_withDensity_eq_integral_toReal_smul hcm.norm.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (norm_nonneg _),smul_eq_mul]
  have hsq : Integrable (fun x => ‖F x‖^2) τ := by
    apply Integrable.of_bound (hF.norm.pow_const 2).aestronglyMeasurable (B^2)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) hB).mpr (hb x)
  have hn : Integrable (fun x => ‖F x‖) τ := by
    apply Integrable.of_bound hF.norm.aestronglyMeasurable B
    filter_upwards with x
    simpa only [norm_norm] using hb x
  have hcs := real_integral_product_sq_le τ (fun x => ‖F x‖) (fun _ => (1:ℝ))
    hsq (by simpa only [one_pow] using (integrable_const (1:ℝ) (μ := τ)))
    (by simpa only [mul_one] using hn)
  simp only [mul_one,one_pow,hchange] at hcs
  have hprod : Integrable (fun x => ‖c x‖*‖F x‖) μ := by
    apply (hc.norm.mul_const B).mono' (hcm.norm.mul hF.norm).aestronglyMeasurable
    filter_upwards with x
    change ‖‖c x‖*‖F x‖‖ ≤ ‖c x‖*B
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
  have hnorm : ‖∫ x, c x*F x ∂μ‖ ≤ ∫ x, ‖c x‖*‖F x‖ ∂μ := by
    apply norm_integral_le_of_norm_le hprod
    filter_upwards with x
    rw [norm_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by
    simpa only [mul_one,mul_comm] using hcs)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ComplexConjugate
variable {d : ℕ}
theorem spatial_shared_integral_sq_le
    (c : Space d → ℂ) (hcm : Measurable c) (hc : Integrable c)
    (U V : Space d × Sphere d → ℂ) (hU : Measurable U) (hV : Measurable V)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hbU : ∀ z, ‖U z‖ ≤ B) (hbV : ∀ z, ‖V z‖ ≤ C) :
    ‖∫ w : Sphere d, (∫ ξ : Space d, c ξ*(U (ξ,w)*star (V (ξ,w)) ))
      ∂sphereMeasure d‖^2 ≤
    (∫ ξ : Space d, ‖c ξ‖) *
      ∫ ξ : Space d, ‖c ξ‖*((∫ w : Sphere d, ‖U (ξ,w)‖^2 ∂sphereMeasure d)*
        (∫ w : Sphere d, ‖V (ξ,w)‖^2 ∂sphereMeasure d)) := by
  let F : Space d → ℂ := fun ξ => ∫ w : Sphere d, U (ξ,w)*star (V (ξ,w)) ∂sphereMeasure d
  have hm : Measurable (fun z : Space d × Sphere d => U z*star (V z)) :=
    hU.mul (continuous_star.measurable.comp hV)
  have hFm : Measurable F := hm.stronglyMeasurable.integral_prod_right'.measurable
  have hbound : ∀ z, ‖U z*star (V z)‖ ≤ B*C := by
    intro z
    rw [norm_mul,norm_star]
    exact mul_le_mul (hbU z) (hbV z) (norm_nonneg _) hB
  have hFb : ∀ ξ, ‖F ξ‖ ≤ B*C*(sphereMeasure d).real univ := by
    intro ξ
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun w => hbound (ξ,w))
  have hi : Integrable (fun z : Space d × Sphere d => c z.1*(U z*star (V z)))
      (volume.prod (sphereMeasure d)) := by
    apply ((hc.norm.comp_fst (sphereMeasure d)).mul_const (B*C)).mono'
      ((hcm.comp measurable_fst).mul hm).aestronglyMeasurable
    filter_upwards with z
    dsimp only [Pi.mul_apply,Function.comp_apply]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound z) (norm_nonneg _)
  have he : (∫ w : Sphere d, (∫ ξ : Space d, c ξ*(U (ξ,w)*star (V (ξ,w))))
      ∂sphereMeasure d) = ∫ ξ : Space d, c ξ*F ξ := by
    simpa only [F,integral_const_mul] using
      (integral_integral_swap (f := fun ξ w => c ξ*(U (ξ,w)*star (V (ξ,w)))) hi).symm
  rw [he]
  have hcs := norm_integral_weighted_sq_le volume c F hcm hc hFm
    (mul_nonneg (mul_nonneg hB hC) (measureReal_nonneg)) hFb
  let G : Space d → ℝ := fun ξ =>
    (∫ w : Sphere d, ‖U (ξ,w)‖^2 ∂sphereMeasure d)*
      (∫ w : Sphere d, ‖V (ξ,w)‖^2 ∂sphereMeasure d)
  have hGm : Measurable G :=
    (hU.norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable.mul
      (hV.norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
  have hG0 : ∀ ξ, 0 ≤ G ξ := fun ξ => mul_nonneg
    (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have hGb : ∀ ξ, G ξ ≤
      (B^2*(sphereMeasure d).real univ)*(C^2*(sphereMeasure d).real univ) := by
    intro ξ
    exact mul_le_mul
      (sphereMoment_le (fun z => U (ξ,z.2)) hB (fun z => hbU (ξ,z.2)) 0)
      (sphereMoment_le (fun z => V (ξ,z.2)) hC (fun z => hbV (ξ,z.2)) 0)
      (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  have hF2 : ∀ ξ, ‖F ξ‖^2 ≤ G ξ := by
    intro ξ
    simpa only [F,G,one_smul] using sphere_shared_integral_sq_le
      (fun w => U (ξ,w)) (fun w => V (ξ,w)) (fun _ => 1)
      (hU.comp (measurable_const.prodMk measurable_id))
      (hV.comp (measurable_const.prodMk measurable_id)) (by simp) hB hC
      (fun w => hbU (ξ,w)) (fun w => hbV (ξ,w))
  have hGi : Integrable (fun ξ => ‖c ξ‖*G ξ) := by
    apply (hc.norm.mul_const ((B^2*(sphereMeasure d).real univ)*
      (C^2*(sphereMeasure d).real univ))).mono' (hcm.norm.mul hGm).aestronglyMeasurable
    filter_upwards with ξ
    dsimp only [Pi.mul_apply]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (hG0 ξ))]
    exact mul_le_mul_of_nonneg_left (hGb ξ) (norm_nonneg _)
  have hFi : Integrable (fun ξ => ‖c ξ‖*‖F ξ‖^2) := by
    apply hGi.mono' (hcm.norm.mul (hFm.norm.pow_const 2)).aestronglyMeasurable
    filter_upwards with ξ
    dsimp only [Pi.mul_apply]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hF2 ξ) (norm_nonneg _)
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (integral_mono hFi hGi (fun ξ => mul_le_mul_of_nonneg_left (hF2 ξ) (norm_nonneg _)))
    (integral_nonneg fun _ => norm_nonneg _))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem spatialSharedAmplitude_measurable {d : ℕ} (c : Space d → ℂ)
    (hcm : Measurable c) (U V : Space d × (ℝ × Sphere d) → ℂ)
    (hU : Measurable U) (hV : Measurable V) :
    Measurable (spatialSharedAmplitude c U V) := by
  have hUV : Measurable (fun p : (ℝ × Sphere d) × Space d =>
      c p.2*(U (p.2,p.1)*star (V (p.2,p.1)))) :=
    (hcm.comp measurable_snd).mul ((hU.comp measurable_swap).mul
      (continuous_star.measurable.comp (hV.comp measurable_swap)))
  exact hUV.stronglyMeasurable.integral_prod_right'.integral_prod_right'.measurable
theorem spatial_shared_shell_le {d : ℕ} (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (c : Space d → ℂ) (hcm : Measurable c) (hc : Integrable c)
    (U V : Space d × (ℝ × Sphere d) → ℂ) (hU : Measurable U) (hV : Measurable V)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hbU : ∀ z, ‖U z‖ ≤ B) (hbV : ∀ z, ‖V z‖ ≤ C)
    (E : ℝ) (hE : ∀ ξ : Space d, independentAngularEnergy a v Ψ
      (fun p => U (ξ,p)) (fun p => V (ξ,p)) ≤ E) :
    (2 : ℝ)^((d : ℝ)*(v-a)) *
      (∫ r : ℝ, ‖spatialSharedAmplitude c U V r‖^2
        ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) ≤
      (∫ ξ : Space d, ‖c ξ‖)^2*E := by
  let μ := PlanarFalconer.sourceAngularShellMeasure v Ψ
  let ℓ := ∫ ξ : Space d, ‖c ξ‖
  let N := (2 : ℝ)^((d : ℝ)*(v-a))
  let G : Space d × ℝ → ℝ := fun p =>
    sphereMoment (fun z => U (p.1,z)) p.2 * sphereMoment (fun z => V (p.1,z)) p.2
  let I : ℝ → ℝ := fun r => ∫ ξ : Space d, ‖c ξ‖*G (ξ,r)
  have hℓ : 0 ≤ ℓ := integral_nonneg (fun _ => norm_nonneg _)
  have hN : 0 ≤ N := Real.rpow_nonneg (by norm_num) _
  have hU' : Measurable (fun p : (Space d × ℝ) × Sphere d => U (p.1.1,(p.1.2,p.2))) :=
    hU.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hV' : Measurable (fun p : (Space d × ℝ) × Sphere d => V (p.1.1,(p.1.2,p.2))) :=
    hV.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hGm : Measurable G :=
    (hU'.norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable.mul
      (hV'.norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
  have hG0 : ∀ p, 0 ≤ G p := fun p => mul_nonneg
    (sphereMoment_nonneg _ _) (sphereMoment_nonneg _ _)
  let K := (B^2*(sphereMeasure d).real univ)*(C^2*(sphereMeasure d).real univ)
  have hGb (p : Space d × ℝ) : G p ≤ K :=
    mul_le_mul (sphereMoment_le (fun z => U (p.1,z)) hB (fun z => hbU (p.1,z)) p.2)
      (sphereMoment_le (fun z => V (p.1,z)) hC (fun z => hbV (p.1,z)) p.2)
      (sphereMoment_nonneg _ _) (by positivity)
  have hi : Integrable (fun p : Space d × ℝ => ‖c p.1‖*G p) (volume.prod μ) := by
    apply ((hc.norm.comp_fst μ).mul_const K).mono'
      ((hcm.norm.comp measurable_fst).mul hGm).aestronglyMeasurable
    filter_upwards with p
    change ‖‖c p.1‖*G p‖ ≤ ‖c p.1‖*K
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (hG0 p))]
    exact mul_le_mul_of_nonneg_left (hGb p) (norm_nonneg _)
  have hIi : Integrable I μ := hi.integral_prod_right
  have hpoint (r : ℝ) : ‖spatialSharedAmplitude c U V r‖^2 ≤ ℓ*I r := by
    exact spatial_shared_integral_sq_le c hcm hc
      (fun p => U (p.1,(r,p.2))) (fun p => V (p.1,(r,p.2)))
      (hU.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
      (hV.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
      hB hC (fun p => hbU (p.1,(r,p.2))) (fun p => hbV (p.1,(r,p.2)))
  have hFi : Integrable (fun r => ‖spatialSharedAmplitude c U V r‖^2) μ := by
    apply (hIi.const_mul ℓ).mono'
      ((spatialSharedAmplitude_measurable c hcm U V hU hV).norm.pow_const 2).aestronglyMeasurable
    filter_upwards with r
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hpoint r
  have hswap : (∫ r, I r ∂μ) = ∫ ξ : Space d, ‖c ξ‖*(∫ r, G (ξ,r) ∂μ) := by
    simpa only [I,integral_const_mul] using
      (integral_integral_swap (f := fun ξ r => ‖c ξ‖*G (ξ,r)) hi).symm
  have hQi : Integrable (fun ξ : Space d => ‖c ξ‖*(∫ r, G (ξ,r) ∂μ)) := by
    simpa only [integral_const_mul] using hi.integral_prod_left
  have hbound : N*(∫ r, I r ∂μ) ≤ ℓ*E := by
    rw [hswap,← integral_const_mul]
    calc
      _ ≤ ∫ ξ : Space d, ‖c ξ‖*E :=
        integral_mono (hQi.const_mul N) (hc.norm.mul_const E) (fun ξ => by
          have he := mul_le_mul_of_nonneg_left (hE ξ) (norm_nonneg (c ξ))
          change N*(‖c ξ‖*(∫ r, G (ξ,r) ∂μ)) ≤ ‖c ξ‖*E
          have hid : N*(‖c ξ‖*(∫ r, G (ξ,r) ∂μ)) =
              ‖c ξ‖*independentAngularEnergy a v Ψ (fun p => U (ξ,p)) (fun p => V (ξ,p)) := by
            dsimp only [independentAngularEnergy,N,G,μ]
            ring
          rw [hid]
          exact he)
      _ = ℓ*E := integral_mul_const E _
  change N*(∫ r, ‖spatialSharedAmplitude c U V r‖^2 ∂μ) ≤ ℓ^2*E
  calc
    _ ≤ N*(∫ r, ℓ*I r ∂μ) := mul_le_mul_of_nonneg_left
      (integral_mono hFi (hIi.const_mul ℓ) hpoint) hN
    _ = ℓ*(N*(∫ r, I r ∂μ)) := by rw [integral_const_mul]; ring
    _ ≤ ℓ*(ℓ*E) := mul_le_mul_of_nonneg_left hbound hℓ
    _ = _ := by ring
theorem spatial_fourier_shared_shell_le {d : ℕ} (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) (j : ℕ)
    (U V : Space d × (ℝ × Sphere d) → ℂ) (hU : Measurable U) (hV : Measurable V)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hbU : ∀ z, ‖U z‖ ≤ B) (hbV : ∀ z, ‖V z‖ ≤ C)
    (E : ℝ) (hE : ∀ ξ : Space d, independentAngularEnergy a v Ψ
      (fun p => U (ξ,p)) (fun p => V (ξ,p)) ≤ E) :
    (2 : ℝ)^((d : ℝ)*(v-a)) *
      (∫ r : ℝ, ‖spatialSharedAmplitude (spatialFourierCoeff δ L hδ hL j) U V r‖^2
        ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) ≤
      (spatialFourierCost (d := d) δ L hδ hL j)^2*E :=
  spatial_shared_shell_le a v Ψ (spatialFourierCoeff δ L hδ hL j)
    (spatialFourierCoeff (d := d) δ L hδ hL j).continuous.measurable
    (spatialFourierCoeff_integrable δ L hδ hL j) U V hU hV hB hC hbU hbV E hE
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ComplexConjugate
variable {d : ℕ}
theorem spatialEndpointFamily_measurable (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (M s : ℝ) (b : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) : Measurable (spatialEndpointFamily μ M s b) := by
  have hm : Measurable (fun z : (Space d × (ℝ × Sphere d)) × Space d =>
      Complex.exp (Complex.I * (z.1.2.1 : ℂ) * (inner ℝ (z.1.2.2 : Space d) z.2 : ℂ)) *
        (spatialFourierPhase s z.1.1 z.2*b z.2 z.1.2.2)) := by
    apply Measurable.mul
    · fun_prop
    · apply Measurable.mul
      · unfold spatialFourierPhase
        fun_prop
      · exact hb.comp (measurable_snd.prodMk measurable_fst.snd.snd)
  have hi : Measurable (fun p : Space d × (ℝ × Sphere d) =>
      ∫ x, Complex.exp (Complex.I * (p.2.1 : ℂ) *
        (inner ℝ (p.2.2 : Space d) x : ℂ)) *
        (spatialFourierPhase s p.1 x*b x p.2.2) ∂μ) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  exact hi.const_smul (M⁻¹ : ℝ)
theorem spatialEndpointFamily_norm_le (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {M : ℝ} (hM : 0 < M) (s : ℝ) (b : Space d → Sphere d → ℂ)
    {B : ℝ} (hB : ∀ x w, ‖b x w‖ ≤ B) (p : Space d × (ℝ × Sphere d)) :
    ‖spatialEndpointFamily μ M s b p‖ ≤ B*μ.real univ/M := by
  apply endpointTransform_norm_le μ hM _ _ p.2.1 p.2.2
  intro x w
  rw [norm_mul,spatialFourierPhase_norm,one_mul]
  exact hB x w
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem AngularAdmissible.spatialMultiplier {n k : ℕ} {D : ℝ}
    {Good : Set (Space (n+2) × Sphere (n+2))}
    {b : Space (n+2) → Sphere (n+2) → ℂ} (h : AngularAdmissible k D Good b)
    (c : Space (n+2) → ℂ) (hc : Measurable c) (hcb : ∀ x, ‖c x‖ ≤ 1) :
    AngularAdmissible k D Good (fun x w => c x*b x w) :=
  ⟨h.1.spatialMultiplier c hc hcb,fun x w hw => h.2 x w (mul_ne_zero_iff.mp hw).2⟩
theorem AngularAdmissible.mono {n k : ℕ} {D E : ℝ}
    {Good Good' : Set (Space (n+2) × Sphere (n+2))}
    {b : Space (n+2) → Sphere (n+2) → ℂ}
    (h : AngularAdmissible k D Good b) (hD : 0 ≤ D) (hDE : D ≤ E)
    (hGood : Good ⊆ Good') : AngularAdmissible k E Good' b := by
  refine ⟨⟨h.1.measurable,h.1.bound,h.1.smooth,?_⟩,fun x w hw => hGood (h.2 x w hw)⟩
  intro e l hl x y hy u hu
  exact (h.1.derivative e l hl x y hy u hu).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD hDE l) (by norm_num : (0:ℝ) ≤ 1))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
private theorem iteratedDeriv_product_bound (f g : ℝ → ℂ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {B C D E : ℝ} (hB : 0 ≤ B) (_hC : 0 ≤ C) (hD : 0 ≤ D) (_hE : 0 ≤ E)
    (t : ℕ) (x : ℝ)
    (hb : ∀ j ≤ t, ‖iteratedDeriv j f x‖ ≤ B*D^j)
    (hc : ∀ j ≤ t, ‖iteratedDeriv j g x‖ ≤ C*E^j) :
    ‖iteratedDeriv t (fun x => f x*g x) x‖ ≤ (B*C)*(D+E)^t := by
  have h := norm_iteratedFDeriv_mul_le hf hg x (WithTop.coe_le_coe.mpr le_top : (t : ℕ∞ω) ≤ ∞)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  apply h.trans
  calc
    _ ≤ ∑ j ∈ Finset.range (t+1), (t.choose j:ℝ)*(B*D^j)*(C*E^(t-j)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjt : j ≤ t := by have := Finset.mem_range.mp hj; omega
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hb j hjt) (Nat.cast_nonneg _))
        (hc (t-j) (Nat.sub_le _ _)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hB (pow_nonneg hD _)))
    _ = (B*C)*(∑ j ∈ Finset.range (t+1), (t.choose j:ℝ)*D^j*E^(t-j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (B*C)*(D+E)^t := by
      congr 1
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro j _
      ring
 theorem ChartSymbolControl.mul {n L : ℕ}
    {b c : Space (n+2) → Sphere (n+2) → ℂ} {B C D E : ℝ}
    (hb : ChartSymbolControl L b B D) (hc : ChartSymbolControl L c C E)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    ChartSymbolControl L (fun x w => b x w*c x w) (B*C) (D+E) := by
  refine ⟨hb.measurable.mul hc.measurable,?_,?_,?_⟩
  · intro x w
    rw [norm_mul]
    exact mul_le_mul (hb.bound x w) (hc.bound x w) (norm_nonneg _) hB
  · intro x e y
    exact (hb.smooth x e y).mul (hc.smooth x e y)
  · intro e t ht x y hy u hu
    exact iteratedDeriv_product_bound _ _ (hb.smooth x e y) (hc.smooth x e y)
      hB hC hD hE t u (fun j hj => hb.derivative e j (hj.trans ht) x y hy u hu)
      (fun j hj => hc.derivative e j (hj.trans ht) x y hy u hu)
 theorem descriptorJetProduct_mul_admissible {n L : ℕ} {ι : Type}
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (F : Finset ι)
    (b : ι → PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere (n+2)))
    (k : ι → ℕ) (v : (j : ι) → Sphere (n+2) → Fin (k j) → Space (n+2))
    (q : Sphere (n+2) → ℂ) {P C D E : ℝ}
    (hP : 0 < P) (hC : 0 < C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hp : ChartSymbolControl L (descriptorJetProduct Q ρ m N σ J i F b S k v) P D)
    (hq : ChartSymbolControl L (fun _ w => q w) C E) :
    AngularAdmissible L (E+D)
      {z | ∀ j ∈ F, z ∈ descriptorEndpointGood Q ρ m N σ J (i+1) (b j)}
      (normalizedEndpoint (C*P)
        (fun x w => q w*descriptorJetProduct Q ρ m N σ J i F b S k v x w)) := by
  refine ⟨(hq.mul hp hC.le hP.le hE hD).normalized
    (mul_pos hC hP) le_rfl (add_nonneg hE hD),?_⟩
  intro x w hw
  have h := normalizedEndpoint_ne_zero (C*P) _ x w hw
  exact descriptorJetProduct_support Q ρ m N σ J i F b S k v x w (mul_ne_zero_iff.mp h).2
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
theorem descriptorJetBound_one_le (d K : ℕ) : 1 ≤ descriptorJetBound d K :=
  (normalizedDescriptorJet_order_bound d K).choose_spec.1
theorem descriptorJetProduct_norm_le {d K : ℕ} {ι : Type} (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (F : Finset ι) (b : ι → PolicyDescriptor) (S : PolicyDescriptor → Finset (Sphere d))
    (k : ι → ℕ) (v : (j : ι) → Sphere d → Fin (k j) → Space d)
    (hsep : ∀ j ∈ F, ∀ w ∈ S (b j), ∀ z ∈ S (b j), w ≠ z →
      descriptorMaskRadius N σ (b j)/2 ≤ dist w z)
    (horder : (∑ j ∈ F, k j) ≤ K)
    (hv : ∀ j ∈ F, ∀ w l, ‖v j w l‖ ≤ 1) (x : Space d) (w : Sphere d) :
    ‖descriptorJetProduct Q ρ m N σ J i F b S k v x w‖ ≤ (descriptorJetBound d K)^K := by
  have hA := descriptorJetBound_one_le d K
  have hbound := (normalizedDescriptorJet_order_bound d K).choose_spec.2
  rw [descriptorJetProduct,norm_prod]
  calc
    _ ≤ ∏ j ∈ F, (descriptorJetBound d K)^(k j) := by
      apply Finset.prod_le_prod (fun j _ => norm_nonneg _)
      intro j hj
      exact hbound Q ρ m N σ J i (b j) (S (b j)) (hsep j hj) (k j)
        ((Finset.single_le_sum (fun l _ => Nat.zero_le (k l)) hj).trans horder)
        (v j w) (hv j hj w) x w
    _ = (descriptorJetBound d K)^(∑ j ∈ F, k j) := Finset.prod_pow_eq_pow_sum F k _
    _ ≤ (descriptorJetBound d K)^K := pow_le_pow_right₀ hA horder
theorem descriptorJetProduct_fixed_measurable {d : ℕ} {ι : Type}
    (Q : DyadicCube d) (ρ : Measure (Space d)) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (F : Finset ι)
    (b : ι → PolicyDescriptor) (S : PolicyDescriptor → Finset (Sphere d))
    (k : ι → ℕ) (v : (j : ι) → Sphere d → Fin (k j) → Space d)
    (hv : ∀ j ∈ F, Measurable (v j)) (x : Space d) :
    Measurable (fun w => descriptorJetProduct Q ρ m N σ J i F b S k v x w) := by
  exact (descriptorJetProduct_measurable Q ρ m N σ J i F b S k v hv).of_uncurry_left
theorem independentAngularEnergy_endpoint_remove_factors {d : ℕ}
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P)
    (f g : Space d → Sphere d → ℂ)
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfC : ∀ x w, ‖f x w‖ ≤ C) (hgD : ∀ x w, ‖g x w‖ ≤ D)
    (p q : Sphere d → ℂ) (hp : Measurable p) (hq : Measurable q)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpA : ∀ w, ‖p w‖ ≤ A) (hqB : ∀ w, ‖q w‖ ≤ B)
    (a t : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure t Ψ)] :
    independentAngularEnergy a t Ψ
      (fun z => p z.2 * endpointTransform μ M f z.1 z.2)
      (fun z => q z.2 * endpointTransform ν P g z.1 z.2) ≤
    A^2*B^2*independentAngularEnergy a t Ψ
      (fun z => endpointTransform μ M f z.1 z.2)
      (fun z => endpointTransform ν P g z.1 z.2) := by
  exact independentAngularEnergy_remove_factors a t Ψ _ _
    (measurable_endpointTransform μ M f hf) (measurable_endpointTransform ν P g hg)
    p q hp hq hA hB
    (div_nonneg (mul_nonneg hC measureReal_nonneg) hM.le)
    (div_nonneg (mul_nonneg hD measureReal_nonneg) hP.le)
    hpA hqB (fun z => endpointTransform_norm_le μ hM f hfC z.1 z.2)
    (fun z => endpointTransform_norm_le ν hP g hgD z.1 z.2)
 theorem endpointTransform_descriptorJetProduct_split {d : ℕ} {ι : Type}
    (Q : DyadicCube d) (hQ : 0 < Q.side)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (F : Finset ι) (b : ι → PolicyDescriptor) (S : PolicyDescriptor → Finset (Sphere d))
    (k : ι → ℕ) (v : (j : ι) → Sphere d → Fin (k j) → Space d)
    (X : List (Fin d → Bool)) (μ : Measure (Space d)) (M : ℝ)
    (f : Space d → Sphere d → ℂ) (r : ℝ) (w : Sphere d) :
    endpointTransform (μ.restrict (Q.descendant X).carrier) M
      (fun x w => descriptorJetProduct Q ρ m N σ J i F b S k v x w * f x w) r w =
    descriptorJetProduct Q ρ m N σ J i
      (F.filter (fun j => descriptorAnchor (b j) ≤ X.length)) b S k v (Q.descendant X).center w *
    endpointTransform (μ.restrict (Q.descendant X).carrier) M
      (fun x w => descriptorJetProduct Q ρ m N σ J i
        (F.filter (fun j => X.length < descriptorAnchor (b j))) b S k v x w * f x w) r w := by
  classical
  rw [← endpointTransform_angular_factor (μ.restrict (Q.descendant X).carrier) M
    (fun x w => descriptorJetProduct Q ρ m N σ J i
      (F.filter (fun j => X.length < descriptorAnchor (b j))) b S k v x w * f x w)
    (fun w => descriptorJetProduct Q ρ m N σ J i
      (F.filter (fun j => descriptorAnchor (b j) ≤ X.length)) b S k v (Q.descendant X).center w) r w]
  unfold endpointTransform
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (Q.descendant X).measurable] with x hx
  rw [descriptorJetProduct_reached_split Q hQ ρ m N σ J i F b S k v X hx w]
  ring
 theorem independentAngularEnergy_descriptorJets_remove {d K : ℕ} {ι τ : Type}
    (Q : DyadicCube d) (hQ : 0 < Q.side)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (F : Finset ι) (G : Finset τ) (b : ι → PolicyDescriptor) (c : τ → PolicyDescriptor)
    (S : PolicyDescriptor → Finset (Sphere d)) (k : ι → ℕ) (l : τ → ℕ)
    (v : (j : ι) → Sphere d → Fin (k j) → Space d)
    (u : (j : τ) → Sphere d → Fin (l j) → Space d)
    (hsepF : ∀ j ∈ F, ∀ w ∈ S (b j), ∀ z ∈ S (b j), w ≠ z →
      descriptorMaskRadius N σ (b j)/2 ≤ dist w z)
    (hsepG : ∀ j ∈ G, ∀ w ∈ S (c j), ∀ z ∈ S (c j), w ≠ z →
      descriptorMaskRadius N σ (c j)/2 ≤ dist w z)
    (horderF : (∑ j ∈ F, k j) ≤ K) (horderG : (∑ j ∈ G, l j) ≤ K)
    (hv : ∀ j ∈ F, ∀ w t, ‖v j w t‖ ≤ 1) (hu : ∀ j ∈ G, ∀ w t, ‖u j w t‖ ≤ 1)
    (hvm : ∀ j ∈ F, Measurable (v j)) (hum : ∀ j ∈ G, Measurable (u j))
    (X Y : List (Fin d → Bool)) (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {M₁ M₂ : ℝ}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (f g : Space d → Sphere d → ℂ)
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hfC : ∀ x w, ‖f x w‖ ≤ C₁) (hgC : ∀ x w, ‖g x w‖ ≤ C₂)
    (a t : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure t Ψ)] :
    independentAngularEnergy a t Ψ
      (fun z => endpointTransform (μ.restrict (Q.descendant X).carrier) M₁
        (fun x w => descriptorJetProduct Q ρ m N σ J i F b S k v x w * f x w) z.1 z.2)
      (fun z => endpointTransform (ν.restrict (Q.descendant Y).carrier) M₂
        (fun x w => descriptorJetProduct Q ρ m N σ J i G c S l u x w * g x w) z.1 z.2) ≤
    ((descriptorJetBound d K)^K)^2 * ((descriptorJetBound d K)^K)^2 *
    independentAngularEnergy a t Ψ
      (fun z => endpointTransform (μ.restrict (Q.descendant X).carrier) M₁
        (fun x w => descriptorJetProduct Q ρ m N σ J i
          (F.filter (fun j => X.length < descriptorAnchor (b j))) b S k v x w * f x w) z.1 z.2)
      (fun z => endpointTransform (ν.restrict (Q.descendant Y).carrier) M₂
        (fun x w => descriptorJetProduct Q ρ m N σ J i
          (G.filter (fun j => Y.length < descriptorAnchor (c j))) c S l u x w * g x w) z.1 z.2) := by
  classical
  simp_rw [endpointTransform_descriptorJetProduct_split Q hQ ρ m N σ J i F b S k v,
    endpointTransform_descriptorJetProduct_split Q hQ ρ m N σ J i G c S l u]
  let A := (descriptorJetBound d K)^K
  have hA : 0 ≤ A := pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le d K)) K
  have hF (H : Finset ι) (hH : H ⊆ F) (x : Space d) (w : Sphere d) :
      ‖descriptorJetProduct Q ρ m N σ J i H b S k v x w‖ ≤ A :=
    descriptorJetProduct_norm_le Q ρ m N σ J i H b S k v
      (fun j hj => hsepF j (hH hj)) ((Finset.sum_le_sum_of_subset hH).trans horderF)
      (fun j hj => hv j (hH hj)) x w
  have hG (H : Finset τ) (hH : H ⊆ G) (x : Space d) (w : Sphere d) :
      ‖descriptorJetProduct Q ρ m N σ J i H c S l u x w‖ ≤ A :=
    descriptorJetProduct_norm_le Q ρ m N σ J i H c S l u
      (fun j hj => hsepG j (hH hj)) ((Finset.sum_le_sum_of_subset hH).trans horderG)
      (fun j hj => hu j (hH hj)) x w
  let FX := F.filter (fun j => X.length < descriptorAnchor (b j))
  let GY := G.filter (fun j => Y.length < descriptorAnchor (c j))
  let RX := F.filter (fun j => descriptorAnchor (b j) ≤ X.length)
  let RY := G.filter (fun j => descriptorAnchor (c j) ≤ Y.length)
  let f' := fun x w => descriptorJetProduct Q ρ m N σ J i FX b S k v x w * f x w
  let g' := fun x w => descriptorJetProduct Q ρ m N σ J i GY c S l u x w * g x w
  have hf' : Measurable (Function.uncurry f') :=
    (descriptorJetProduct_measurable Q ρ m N σ J i FX b S k v
      (fun j hj => hvm j ((Finset.filter_subset _ _) hj))).mul hf
  have hg' : Measurable (Function.uncurry g') :=
    (descriptorJetProduct_measurable Q ρ m N σ J i GY c S l u
      (fun j hj => hum j ((Finset.filter_subset _ _) hj))).mul hg
  have hf'C (x : Space d) (w : Sphere d) : ‖f' x w‖ ≤ A*C₁ := by
    change ‖descriptorJetProduct Q ρ m N σ J i FX b S k v x w * f x w‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hF FX (Finset.filter_subset _ _) x w) (hfC x w) (norm_nonneg _) hA
  have hg'C (x : Space d) (w : Sphere d) : ‖g' x w‖ ≤ A*C₂ := by
    change ‖descriptorJetProduct Q ρ m N σ J i GY c S l u x w * g x w‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hG GY (Finset.filter_subset _ _) x w) (hgC x w) (norm_nonneg _) hA
  exact independentAngularEnergy_endpoint_remove_factors
    (μ.restrict (Q.descendant X).carrier) (ν.restrict (Q.descendant Y).carrier)
    hM₁ hM₂ f' g' hf' hg' (mul_nonneg hA hC₁) (mul_nonneg hA hC₂) hf'C hg'C
    (fun w => descriptorJetProduct Q ρ m N σ J i RX b S k v (Q.descendant X).center w)
    (fun w => descriptorJetProduct Q ρ m N σ J i RY c S l u (Q.descendant Y).center w)
    (descriptorJetProduct_fixed_measurable Q ρ m N σ J i RX b S k v
      (fun j hj => hvm j ((Finset.filter_subset _ _) hj)) _)
    (descriptorJetProduct_fixed_measurable Q ρ m N σ J i RY c S l u
      (fun j hj => hum j ((Finset.filter_subset _ _) hj)) _)
    hA hA (hF RX (Finset.filter_subset _ _) _) (hG RY (Finset.filter_subset _ _) _) a t Ψ
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
namespace MaskJetIndex
theorem fderiv_value {d : ℕ} (j : MaskJetIndex d) {B : Space d → ℂ}
    (hB : ContDiff ℝ ∞ B) (z v : Space d) (hv : ‖v‖ ≤ 1) :
    fderiv ℝ (j.value B) z v = (j.prepend v hv).value B z := by
  have hd := (hB.iteratedFDeriv_right (show (∞ : ℕ∞ω)+j.order ≤ ∞ by exact_mod_cast (le_top : (⊤ : ℕ∞) + j.order ≤ ⊤))).differentiable
    (by simp)
  change fderiv ℝ (fun y => iteratedFDeriv ℝ j.order B y j.vectors) z v = _
  rw [fderiv_continuousMultilinear_apply_const_apply (hd z)]
  rfl
end MaskJetIndex
theorem complex_clm_coordinate_expansion {d : ℕ} (L : Space d →L[ℝ] ℂ) (z : Space d) :
    L z = ∑ i : Fin d, (z i : ℂ)*L ((EuclideanSpace.basisFun (Fin d) ℝ) i) := by
  have h := congrArg L ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.sum_repr z)
  simpa only [map_sum,map_smul,OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_repr,smul_eq_mul,
    Complex.real_smul] using h.symm
theorem MaskJetIndex.fderiv_comp {d : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : MaskJetIndex d) {B : Space d → ℂ} (hB : ContDiff ℝ ∞ B)
    {g : E → Space d} (hg : ContDiff ℝ ∞ g) (z v : E) :
    fderiv ℝ (fun u => j.value B (g u)) z v =
      ∑ i : Fin d, ((fderiv ℝ g z v) i : ℂ)*
        (j.prepend ((EuclideanSpace.basisFun (Fin d) ℝ) i)
          (by simp)).value B (g z) := by
  change fderiv ℝ (j.value B ∘ g) z v = _
  rw [_root_.fderiv_comp z ((j.value_contDiff hB).differentiable (by simp)).differentiableAt
    (hg.differentiable (by simp)).differentiableAt]
  change fderiv ℝ (j.value B) (g z) (fderiv ℝ g z v) = _
  rw [complex_clm_coordinate_expansion]
  apply Finset.sum_congr rfl
  intro i _
  rw [j.fderiv_value hB (g z) _ (by simp)]
namespace MaskJetTerm
variable {ι X E H : Type} {d : ℕ}
  [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
theorem value_contDiff (T : MaskJetTerm ι d E) (B : ι → X → Space d → ℂ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (x : X) : ContDiff ℝ ∞ (T.value B x) :=
  T.coefficient_smooth.mul (contDiff_prod (fun i _ =>
    ((T.jet i).value_contDiff (hB i x)).comp T.point_smooth))
theorem derivativeTerm_order [DecidableEq ι] (T : MaskJetTerm ι d E) (v : E)
    (a : Unit ⊕ (ι × Fin d)) : (T.derivativeTerm v a).order ≤ T.order+1 := by
  rcases a with a | ⟨i,j⟩
  · exact Nat.le_succ _
  · have he : (fun l => ((Function.update T.jet i
        ((T.jet i).prepend ((EuclideanSpace.basisFun (Fin d) ℝ) j) (by simp))) l).order) =
        Function.update (fun l => (T.jet l).order) i ((T.jet i).order+1) := by
      funext l
      by_cases hl : l = i
      · subst l; simp [MaskJetIndex.prepend]
      · simp [Function.update_of_ne hl]
    change (∑ l, ((Function.update T.jet i _ l)).order) ≤ (∑ l, (T.jet l).order)+1
    rw [he,Finset.sum_update_of_mem (Finset.mem_univ i),Finset.sdiff_singleton_eq_erase]
    have hs := Finset.add_sum_erase Finset.univ (fun l => (T.jet l).order) (Finset.mem_univ i)
    omega
private theorem fderiv_product [DecidableEq ι] (f : ι → E → ℂ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (z v : E) :
    fderiv ℝ (fun z => ∏ i, f i z) z v =
      ∑ i, (∏ j ∈ Finset.univ.erase i, f j z)*fderiv ℝ (f i) z v := by
  have he := congrArg (fun L : E →L[ℝ] ℂ => L v)
    (fderiv_finsetProd (u := Finset.univ) (x := z)
      (fun i _ => ((hf i).differentiable (by simp)).differentiableAt))
  simpa only [sum_apply,smul_apply,smul_eq_mul] using he
private theorem derivativeTerm_value_right [DecidableEq ι]
    (T : MaskJetTerm ι d E) (B : ι → X → Space d → ℂ) (v : E)
    (i : ι) (j : Fin d) (x : X) (z : E) :
    (T.derivativeTerm v (.inr (i,j))).value B x z =
      T.coefficient z*((fderiv ℝ T.point z v) j : ℂ)*
      ((T.jet i).prepend ((EuclideanSpace.basisFun (Fin d) ℝ) j) (by simp)).value
        (B i x) (T.point z)*
      ∏ l ∈ Finset.univ.erase i, (T.jet l).value (B l x) (T.point z) := by
  have he : (fun l => ((Function.update T.jet i
      ((T.jet i).prepend ((EuclideanSpace.basisFun (Fin d) ℝ) j) (by simp))) l).value
        (B l x) (T.point z)) =
      Function.update (fun l => (T.jet l).value (B l x) (T.point z)) i
        (((T.jet i).prepend ((EuclideanSpace.basisFun (Fin d) ℝ) j) (by simp)).value
          (B i x) (T.point z)) := by
    funext l
    by_cases hl : l = i
    · subst l; simp
    · simp [Function.update_of_ne hl]
  dsimp only [derivativeTerm]
  change (T.coefficient z*((fderiv ℝ T.point z v) j : ℂ))*_ = _
  rw [he,Finset.prod_update_of_mem (Finset.mem_univ i),Finset.sdiff_singleton_eq_erase]
  ring
theorem derivative_value [DecidableEq ι] (T : MaskJetTerm ι d E)
    (B : ι → X → Space d → ℂ) (hB : ∀ i x, ContDiff ℝ ∞ (B i x))
    (v : E) (x : X) (z : E) :
    ∑ a : Unit ⊕ (ι × Fin d), (T.derivativeTerm v a).value B x z =
      fderiv ℝ (T.value B x) z v := by
  let f : ι → E → ℂ := fun i z => (T.jet i).value (B i x) (T.point z)
  have hf (i : ι) : ContDiff ℝ ∞ (f i) :=
    ((T.jet i).value_contDiff (hB i x)).comp T.point_smooth
  have hprod : ContDiff ℝ ∞ (fun z => ∏ i, f i z) := contDiff_prod (fun i _ => hf i)
  change _ = fderiv ℝ (fun z => T.coefficient z*∏ i, f i z) z v
  rw [fderiv_fun_mul (T.coefficient_smooth.differentiable (by simp)).differentiableAt
    (hprod.differentiable (by simp)).differentiableAt]
  simp only [add_apply,smul_apply,smul_eq_mul,Fintype.sum_sum_type,Fintype.sum_unique,
    Fintype.sum_prod_type]
  rw [fderiv_product f hf z v]
  change (fderiv ℝ T.coefficient z v)*(∏ i, f i z)+_ = _
  have hsum : (∑ i : ι, ∑ j : Fin d,
      (T.derivativeTerm v (.inr (i,j))).value B x z) =
      T.coefficient z*∑ i, (∏ l ∈ Finset.univ.erase i, f l z)*fderiv ℝ (f i) z v := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [MaskJetIndex.fderiv_comp (T.jet i) (hB i x) T.point_smooth z v]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [derivativeTerm_value_right]
    dsimp only [f]
    ring
  rw [hsum]
  ring
end MaskJetTerm
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
namespace DescriptorJetSymbol
variable {n K L : ℕ} {F : Finset PolicyDescriptor} {D : ℝ}
 theorem multiplier_measurable (f : DescriptorJetSymbol n K L F D) (A : ℝ) :
    Measurable (Function.uncurry (f.multiplier A)) :=
  (f.spatial_measurable.comp measurable_fst).mul measurable_const |>.mul
    f.angular_control.measurable
 theorem multiplier_bound (f : DescriptorJetSymbol n K L F D) {A : ℝ} (hA : 0 < A)
    (x : Space (n+2)) (w : Sphere (n+2)) : ‖f.multiplier A x w‖ ≤ A⁻¹ := by
  rw [multiplier,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hA.le)]
  calc
    _ ≤ (1*A⁻¹)*1 := mul_le_mul
      (mul_le_mul_of_nonneg_right (f.spatial_bound x) (inv_nonneg.mpr hA.le))
      (f.angular_control.bound x w) (norm_nonneg _) (by positivity)
    _ = _ := by ring
 theorem value_measurable (f : DescriptorJetSymbol n K L F D)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ)
    (S : PolicyDescriptor → Finset (Sphere (n+2))) (A : ℝ) :
    Measurable (Function.uncurry (f.value Q ρ m N σ J i S A)) := by
  have hp := descriptorJetProduct_measurable Q ρ m N σ J i F id S
    (fun b => (f.jet b).order) (fun b _ => (f.jet b).vectors) (fun _ _ => measurable_const)
  exact hp.mul (f.multiplier_measurable A)
 theorem value_norm_le (f : DescriptorJetSymbol n K L F D)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (hsep : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z →
      descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) (x : Space (n+2)) (w : Sphere (n+2)) :
    ‖f.value Q ρ m N σ J i S A x w‖ ≤ ((descriptorJetBound (n+2) K)^K)*A⁻¹ := by
  rw [value,norm_mul]
  exact mul_le_mul
    (descriptorJetProduct_norm_le Q ρ m N σ J i F id S
      (fun b => (f.jet b).order) (fun b _ => (f.jet b).vectors)
      hsep f.order_le (fun b _ _ => (f.jet b).norm_vectors) x w)
    (f.multiplier_bound hA x w) (norm_nonneg _)
    (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _)
 theorem value_admissible (f : DescriptorJetSymbol n K L F D)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ)
    (S : PolicyDescriptor → Finset (Sphere (n+2))) {A E : ℝ}
    (hA : 0 < A) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hjet : ChartSymbolControl L
      (descriptorJetProduct Q ρ m N σ J i F id S
        (fun b => (f.jet b).order) (fun b _ => (f.jet b).vectors)) A E) :
    AngularAdmissible L (D+E)
      {z | ∀ b ∈ F, z ∈ descriptorEndpointGood Q ρ m N σ J (i+1) b}
      (f.value Q ρ m N σ J i S A) := by
  have h := (descriptorJetProduct_mul_admissible Q ρ m N σ J i F id S
    (fun b => (f.jet b).order) (fun b _ => (f.jet b).vectors) (fun w => f.angular w)
    hA (by norm_num) hE hD hjet f.angular_control).spatialMultiplier
      f.spatial f.spatial_measurable f.spatial_bound
  have he : f.value Q ρ m N σ J i S A = fun x w => f.spatial x*
      normalizedEndpoint A (fun x w => f.angular w*
        descriptorJetProduct Q ρ m N σ J i F id S
          (fun b => (f.jet b).order) (fun b _ => (f.jet b).vectors) x w) x w := by
    funext x w
    simp only [value,multiplier,normalizedEndpoint]
    ring
  rw [he]
  simpa only [one_mul,id_eq] using h
 theorem energy_remove_reached (f g : DescriptorJetSymbol n K L F D)
    (Q : DyadicCube (n+2)) (hQ : 0 < Q.side)
    (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (hsep : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z →
      descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) (X Y : List (Fin (n+2) → Bool))
    (μ ν : Measure (Space (n+2))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (a t : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure t Ψ)] :
    independentAngularEnergy a t Ψ
      (fun z => endpointTransform (μ.restrict (Q.descendant X).carrier) M
        (f.value Q ρ m N σ J i S A) z.1 z.2)
      (fun z => endpointTransform (ν.restrict (Q.descendant Y).carrier) P
        (g.value Q ρ m N σ J i S A) z.1 z.2) ≤
    ((descriptorJetBound (n+2) K)^K)^2 * ((descriptorJetBound (n+2) K)^K)^2 *
    independentAngularEnergy a t Ψ
      (fun z => endpointTransform (μ.restrict (Q.descendant X).carrier) M
        ((f.restrict (F.filter (fun b => X.length < descriptorAnchor b))
          (Finset.filter_subset _ _)).value Q ρ m N σ J i S A) z.1 z.2)
      (fun z => endpointTransform (ν.restrict (Q.descendant Y).carrier) P
        ((g.restrict (F.filter (fun b => Y.length < descriptorAnchor b))
          (Finset.filter_subset _ _)).value Q ρ m N σ J i S A) z.1 z.2) := by
  exact independentAngularEnergy_descriptorJets_remove Q hQ ρ m N σ J i F F id id S
    (fun b => (f.jet b).order) (fun b => (g.jet b).order)
    (fun b _ => (f.jet b).vectors) (fun b _ => (g.jet b).vectors)
    hsep hsep f.order_le g.order_le
    (fun b _ _ => (f.jet b).norm_vectors) (fun b _ _ => (g.jet b).norm_vectors)
    (fun _ _ => measurable_const) (fun _ _ => measurable_const)
    X Y μ ν hM hP (f.multiplier A) (g.multiplier A)
    (f.multiplier_measurable A) (g.multiplier_measurable A)
    (inv_nonneg.mpr hA.le) (inv_nonneg.mpr hA.le)
    (f.multiplier_bound hA) (g.multiplier_bound hA) a t Ψ
end DescriptorJetSymbol
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
open scoped ContDiff
namespace DescriptorJetSymbol
variable {n K L : ℕ} {F : Finset PolicyDescriptor} {D : ℝ}
 theorem spatialMultiplier_value (f : DescriptorJetSymbol n K L F D)
    (c : Space (n+2) → ℂ) (hc : Measurable c) (hcb : ∀ x, ‖c x‖ ≤ 1)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (x : Space (n+2)) (w : Sphere (n+2)) :
    (f.spatialMultiplier c hc hcb).value Q ρ m N σ J i S A x w =
      c x*f.value Q ρ m N σ J i S A x w := by
  simp only [value,multiplier,spatialMultiplier]
  ring
 theorem conj_value (f : DescriptorJetSymbol n K L F D)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (x : Space (n+2)) (w : Sphere (n+2)) :
    f.conj.value Q ρ m N σ J i S A x w = star (f.value Q ρ m N σ J i S A x w) := by
  simp only [value,multiplier,conj,map_mul,map_prod,descriptorJetProduct,
    normalizedDescriptorJet,Complex.star_def,Complex.conj_ofReal]
  rfl
end DescriptorJetSymbol
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
theorem chartPole_inner {n : ℕ} (v : Space (n+2)) :
    inner ℝ (chartPole n) v = v 0 := by
  rw [PiLp.inner_apply,Fin.sum_univ_succ]
  simp [chartPole,coordinateJoin_eq]
theorem transverse_coordinate_bounds {n : ℕ} (y : Space n) (u : ℝ) :
    ‖y‖ ≤ ‖transverseLift y+u•chartAxis n‖ ∧
      |u| ≤ ‖transverseLift y+u•chartAxis n‖ := by
  have he : ‖transverseLift y+u•chartAxis n‖^2 = ‖y‖^2+u^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,transverseLift_inner_axis,
      mul_zero,mul_zero,add_zero,transverseLift_norm,norm_smul,
      chartAxis_norm,mul_one,Real.norm_eq_abs,sq_abs]
  constructor
  · nlinarith [norm_nonneg y,norm_nonneg (transverseLift y+u•chartAxis n),sq_nonneg u]
  · nlinarith [abs_nonneg u,sq_abs u,norm_nonneg (transverseLift y+u•chartAxis n),
      sq_nonneg ‖y‖]
theorem rotated_cap_coordinate_bounds {n : ℕ}
    (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (y : Space n) (u : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ ≤ 1/2)
    (hcap : ‖(sphereMap e (gnomonicChart (coordinateJoin y u)) : Space (n+2)) -
      e (chartPole n)‖ ≤ δ) :
    ‖transverseLift y+u•chartAxis n‖ ≤ 2*δ ∧ ‖y‖ ≤ 2*δ ∧ |u| ≤ 2*δ := by
  have hc : ‖(gnomonicChart (coordinateJoin y u) : Space (n+2))-chartPole n‖ ≤ δ := by
    change ‖e (gnomonicChart (coordinateJoin y u)) - e (chartPole n)‖ ≤ δ at hcap
    rwa [← e.map_sub,e.norm_map] at hcap
  have ho : inner ℝ (chartPole n) (transverseLift y+u•chartAxis n) = 0 := by
    rw [inner_add_right,real_inner_smul_right,chartPole_inner_transverse,
      chartPole_inner_axis,mul_zero,add_zero]
  have hnear : ‖‖chartPole n+(transverseLift y+u•chartAxis n)‖⁻¹ •
      (chartPole n+(transverseLift y+u•chartAxis n))-chartPole n‖ ≤ δ := by
    simpa only [gnomonicChart_coordinateJoin,normalizedLine,add_assoc] using hc
  have hh := small_cap_chart_displacement (chartPole_norm n) ho hδ hsmall hnear
  exact ⟨hh,(transverse_coordinate_bounds y u).1.trans hh,
    (transverse_coordinate_bounds y u).2.trans hh⟩
theorem cap_mem_rotated_north {n : ℕ}
    (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (z : Sphere (n+2))
    {δ : ℝ} (hsmall : δ ≤ 1/2)
    (hcap : ‖(z : Space (n+2))-e (chartPole n)‖ ≤ δ) :
    sphereMap e.symm z ∈ northHemisphere (n+1) := by
  have hi := abs_real_inner_le_norm (e (chartPole n)) ((z : Space (n+2))-e (chartPole n))
  rw [e.norm_map,chartPole_norm,one_mul,inner_sub_right,
    real_inner_self_eq_norm_sq,e.norm_map,chartPole_norm,one_pow] at hi
  have hp : 0 < inner ℝ (e (chartPole n)) (z : Space (n+2)) := by
    have hh := (neg_le_abs (inner ℝ (e (chartPole n)) (z : Space (n+2))-1)).trans
      (hi.trans hcap)
    linarith
  change 0 < (e.symm (z : Space (n+2))) 0
  rw [← chartPole_inner,← inner_isometry_pullback]
  exact hp
theorem cap_amplitude_chart_support {n : ℕ}
    (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (b : Sphere (n+2) → ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ ≤ 1/2)
    (hcap : ∀ z, b z ≠ 0 → ‖(z : Space (n+2))-e (chartPole n)‖ ≤ δ) :
    (∀ z, sphereMap e.symm z ∉ northHemisphere (n+1) → b z = 0) ∧
    (∀ y : Space n, 1 < ‖y‖ → ∀ u, rotatedChartAmplitude e b y u = 0) ∧
    (∀ y : Space n, tsupport (rotatedChartAmplitude e b y) ⊆ Icc (-1 : ℝ) 1) := by
  have hcoord (y : Space n) (u : ℝ) (h : rotatedChartAmplitude e b y u ≠ 0) :
      ‖y‖ ≤ 1 ∧ |u| ≤ 1 := by
    have hc := rotated_cap_coordinate_bounds e y u hδ hsmall
      (hcap (sphereMap e (gnomonicChart (coordinateJoin y u))) h)
    exact ⟨hc.2.1.trans (by linarith),hc.2.2.trans (by linarith)⟩
  refine ⟨?_,?_,?_⟩
  · intro z hz
    by_contra h
    exact hz (cap_mem_rotated_north e z hsmall (hcap z h))
  · intro y hy u
    by_contra h
    exact (not_le_of_gt hy) (hcoord y u h).1
  · intro y
    apply closure_minimal _ isClosed_Icc
    intro u hu
    exact abs_le.mp (hcoord y u hu).2
theorem cap_amplitude_chart_radius {n : ℕ}
    (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (b : Sphere (n+2) → ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ ≤ 1/2)
    (hcap : ∀ z, b z ≠ 0 → ‖(z : Space (n+2))-e (chartPole n)‖ ≤ δ)
    (y : Space n) :
    ∀ u ∈ tsupport (rotatedChartAmplitude e b y),
      ‖transverseLift y+u•chartAxis n‖ ≤ 2*δ := by
  have hs : tsupport (rotatedChartAmplitude e b y) ⊆
      {u : ℝ | ‖transverseLift y+u•chartAxis n‖ ≤ 2*δ} := by
    apply closure_minimal
    · intro u hu
      exact (rotated_cap_coordinate_bounds e y u hδ hsmall
        (hcap (sphereMap e (gnomonicChart (coordinateJoin y u))) hu)).1
    · exact isClosed_le (by fun_prop) continuous_const
  exact fun u hu => hs hu
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem failed_test_adapted_phase_lower {n : ℕ} {w d : Space (n+2)}
    (hw : ‖w‖ = 1) {τ : ℝ} (hτ : 0 < τ)
    (hbad : τ < ‖perpendicularPart w d‖) :
    ∃ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), e (chartPole n) = w ∧
      ∀ (y : Space n) (v : Space (n+2)) (u : ℝ),
        ‖transverseLift y+u•chartAxis n‖ ≤ 1 →
        ‖v-d‖+4*‖transverseLift y+u•chartAxis n‖*‖d‖ ≤ τ/2 →
        τ/4 ≤ |deriv (fun x => inner ℝ
          (normalizedLine (chartPole n+transverseLift y) (chartAxis n) x) (e.symm v)) u| := by
  obtain ⟨t,ht,hwt,hl⟩ := perpendicular_failure_chart_nonstationary hw hτ hbad
  obtain ⟨e,he₀,he₁⟩ := exists_adapted_chart_frame hw ht hwt
  refine ⟨e,he₀,?_⟩
  intro y v u hsmall herr
  have hy : inner ℝ w (e (transverseLift y)) = 0 := by
    rw [← he₀,e.inner_map_map]
    exact chartPole_inner_transverse y
  have heq : ‖e (transverseLift y)+u•t‖ = ‖transverseLift y+u•chartAxis n‖ := by
    rw [← he₁,← e.map_smul,← e.map_add,e.norm_map]
  have hsmall' : ‖e (transverseLift y)+u•t‖ ≤ 1 := by rw [heq]; exact hsmall
  have herr' : ‖v-d‖+4*‖e (transverseLift y)+u•t‖*‖d‖ ≤ τ/2 := by
    rw [heq]
    exact herr
  have hh := hl (e (transverseLift y)) v u hy hsmall' herr'
  have hp : (fun x => inner ℝ (normalizedLine (w+e (transverseLift y)) t x) v) =
      (fun x => inner ℝ
        (normalizedLine (chartPole n+transverseLift y) (chartAxis n) x) (e.symm v)) := by
    funext x
    rw [← he₀,← he₁,← e.map_add,normalizedLine_isometry,inner_isometry_pullback]
  rw [hp] at hh
  exact hh
theorem failed_test_sphere_nonstationary (hpublished : PublishedGnomonicSurface)
    (n m : ℕ) (hn : 1 ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (w d : Space (n+2)) (τ : ℝ),
      ‖w‖ = 1 → 0 < τ → τ < ‖perpendicularPart w d‖ →
      ∃ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), e (chartPole n) = w ∧
        ∀ (v : Space (n+2)) (b : Sphere (n+2) → ℂ), Measurable b →
          (∀ z, sphereMap e.symm z ∉ northHemisphere (n+1) → b z = 0) →
          (∀ y : Space n, 1 < ‖y‖ → ∀ u, rotatedChartAmplitude e b y u = 0) →
          (∀ y : Space n, ‖y‖ ≤ 1 → ContDiff ℝ ∞ (rotatedChartAmplitude e b y)) →
          (∀ y : Space n, ‖y‖ ≤ 1 →
            tsupport (rotatedChartAmplitude e b y) ⊆ Icc (-1 : ℝ) 1) →
          ∀ (M C D Λ : ℝ), 0 ≤ C → 1 ≤ D → 0 < Λ →
          (∀ z, ‖b z‖ ≤ M) → ‖v‖ ≤ (τ/4)*D →
          (∀ y : Space n, ‖y‖ ≤ 1 → ∀ u ∈ tsupport (rotatedChartAmplitude e b y),
            ‖transverseLift y+u•chartAxis n‖ ≤ 1 ∧
            ‖v-d‖+4*‖transverseLift y+u•chartAxis n‖*‖d‖ ≤ τ/2) →
          (∀ k ≤ m, ∀ y : Space n, ‖y‖ ≤ 1 → ∀ u ∈ tsupport (rotatedChartAmplitude e b y),
            ‖iteratedDeriv k (rotatedChartAmplitude e b y) u‖ ≤ C*D^k) →
          ‖∫ z : Sphere (n+2),
            Complex.exp (Complex.I*(Λ : ℂ)*(inner ℝ (z : Space (n+2)) v : ℂ))*b z
            ∂sphereMeasure (n+2)‖ ≤ A*C*(D/(Λ*(τ/4)))^m := by
  obtain ⟨A,hA,he⟩ := rotated_sphere_chart_nonstationary hpublished n m hn
  refine ⟨A,hA,?_⟩
  intro w d τ hw hτ hbad
  obtain ⟨e,hew,hl⟩ := failed_test_adapted_phase_lower hw hτ hbad
  refine ⟨e,hew,?_⟩
  intro v b hb hs hout hsmooth hsupport M C D Λ hC hD hΛ hM hv herr hder
  apply he e v b hb hs hout hsmooth hsupport M C D Λ (τ/4) hC hD hΛ
    (by positivity) hM hv
  · intro y hy u hu
    exact hl y v u (herr y hy u hu).1 (herr y hy u hu).2
  · exact hder
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem failed_cap_sphere_nonstationary (hpublished : PublishedGnomonicSurface)
    (n m : ℕ) (hn : 1 ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (w d : Space (n+2)) (τ δ : ℝ),
      ‖w‖ = 1 → 0 < τ → 0 ≤ δ → δ ≤ 1/2 → τ < ‖perpendicularPart w d‖ →
      ∃ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), e (chartPole n) = w ∧
        ∀ (v : Space (n+2)) (b : Sphere (n+2) → ℂ), Measurable b →
          (∀ z, b z ≠ 0 → ‖(z : Space (n+2))-w‖ ≤ δ) →
          (∀ y : Space n, ‖y‖ ≤ 1 → ContDiff ℝ ∞ (rotatedChartAmplitude e b y)) →
          ∀ (M C D Λ : ℝ), 0 ≤ C → 1 ≤ D → 0 < Λ →
          (∀ z, ‖b z‖ ≤ M) → ‖v‖ ≤ (τ/4)*D →
          ‖v-d‖+8*δ*‖d‖ ≤ τ/2 →
          (∀ k ≤ m, ∀ y : Space n, ‖y‖ ≤ 1 → ∀ u ∈ tsupport (rotatedChartAmplitude e b y),
            ‖iteratedDeriv k (rotatedChartAmplitude e b y) u‖ ≤ C*D^k) →
          ‖∫ z : Sphere (n+2),
            Complex.exp (Complex.I*(Λ : ℂ)*(inner ℝ (z : Space (n+2)) v : ℂ))*b z
            ∂sphereMeasure (n+2)‖ ≤ A*C*(D/(Λ*(τ/4)))^m := by
  obtain ⟨A,hA,he⟩ := failed_test_sphere_nonstationary hpublished n m hn
  refine ⟨A,hA,?_⟩
  intro w d τ δ hw hτ hδ hδsmall hbad
  obtain ⟨e,hew,hestimate⟩ := he w d τ hw hτ hbad
  refine ⟨e,hew,?_⟩
  intro v b hb hcap hsmooth M C D Λ hC hD hΛ hM hv herr hder
  have hc : ∀ z, b z ≠ 0 → ‖(z : Space (n+2))-e (chartPole n)‖ ≤ δ := by
    simpa only [hew] using hcap
  obtain ⟨hs,hout,hsupport⟩ := cap_amplitude_chart_support e b hδ hδsmall hc
  apply hestimate v b hb hs hout hsmooth (fun y _ => hsupport y)
    M C D Λ hC hD hΛ hM hv
  · intro y _ u hu
    have hr := cap_amplitude_chart_radius e b hδ hδsmall hc y u hu
    refine ⟨hr.trans (by linarith),?_⟩
    have hm := mul_le_mul_of_nonneg_right hr (norm_nonneg d)
    nlinarith
  · exact hder
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
private theorem offPole_center_gap {d : ℕ} (v : Space d) (hv : ‖v‖ = 1)
    (c z : Sphere d) {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ≤ ε/64)
    (hnear : ‖(z : Space d)-(c : Space d)‖ ≤ δ)
    (hgap : ε ≤ ‖perpendicularPart (z : Space d) v‖) :
    ε/4 < ‖perpendicularPart (c : Space d) v‖ := by
  have he := perpendicularPart_test_error (sphere_norm c) (sphere_norm z) v v
  simp only [sub_self,norm_zero,hv,mul_one,zero_add] at he
  rw [norm_sub_rev (c : Space d) (z : Space d)] at he
  have ht : ‖perpendicularPart (z : Space d) v‖ ≤
      ‖perpendicularPart (c : Space d) v‖ +
        ‖perpendicularPart (c : Space d) v-perpendicularPart (z : Space d) v‖ := by
    calc
      _ = ‖perpendicularPart (c : Space d) v -
          (perpendicularPart (c : Space d) v-perpendicularPart (z : Space d) v)‖ := by
        congr 1
        abel
      _ ≤ _ := norm_sub_le _ _
  nlinarith
theorem sphere_offPole_decay (hpublished : PublishedGnomonicSurface)
    (n m : ℕ) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (v : Space (n+2)) (b : Sphere (n+2) → ℂ),
      ‖v‖ = 1 → Measurable b →
      (∀ w, b w ≠ 0 → ε ≤ ‖perpendicularPart (w : Space (n+2)) v‖) →
      (∀ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), ∀ y : Space n, ‖y‖ ≤ 1 →
        ContDiff ℝ ∞ (rotatedChartAmplitude e b y)) →
      ∀ (M C D Λ : ℝ), 0 ≤ C → 1 ≤ D → 0 < Λ →
      (∀ w, ‖b w‖ ≤ M) →
      (∀ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), ∀ y : Space n, ‖y‖ ≤ 1 →
        ∀ k ≤ m, ∀ u ∈ Icc (-1 : ℝ) 1,
          ‖iteratedDeriv k (rotatedChartAmplitude e b y) u‖ ≤ C*D^k) →
      ‖∫ w : Sphere (n+2),
        Complex.exp (Complex.I*(Λ : ℂ)*(inner ℝ (w : Space (n+2)) v : ℂ))*b w
        ∂sphereMeasure (n+2)‖ ≤ K*C*(D/Λ)^m := by
  classical
  let δ := min (ε/64) (1/4 : ℝ)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδε : δ ≤ ε/64 := min_le_left _ _
  have hδsmall : δ ≤ 1/2 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨H,hH,hpartition⟩ := quantitative_smooth_cap_partition n m
  obtain ⟨S,η,_hcard,_hoverlap,hηmeas,hηsum,hηnorm,hηcap,hηsmooth,hηder⟩ :=
    hpartition δ hδ (hδsmall.trans (by norm_num))
  obtain ⟨A,hA,hestimate⟩ := failed_cap_sphere_nonstationary hpublished n m hn
  let τ := ε/4
  have hτ : 0 < τ := by dsimp [τ]; positivity
  let q := max 1 (max δ⁻¹ (4/τ))
  have hq : 1 ≤ q := le_max_left _ _
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hqδ : δ⁻¹ ≤ q := (le_max_left _ _).trans (le_max_right _ _)
  have hqτ : 4/τ ≤ q := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨(S.card : ℝ)*A*(2^m*H)*(q/(τ/4))^m,by positivity,?_⟩
  intro v b hv hb hgap hsmooth M C D Λ hC hD hΛ hM hder
  let bcap : Sphere (n+2) → Sphere (n+2) → ℂ :=
    fun c w => (η c w : ℂ)*b w
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hqD : 1 ≤ q*D := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hD)]
  have hqD0 : 0 ≤ q*D := zero_le_one.trans hqD
  have hDb : D ≤ q*D := le_mul_of_one_le_left hD0 hq
  have hDδ : δ⁻¹ ≤ q*D := hqδ.trans (le_mul_of_one_le_right hq0 hD)
  have hDτ : 1 ≤ (τ/4)*(q*D) := by
    have hbound : 4/τ ≤ q*D := hqτ.trans (le_mul_of_one_le_right hq0 hD)
    have hh := (div_le_iff₀ hτ).mp hbound
    nlinarith
  have hbcMeas (c : Sphere (n+2)) : Measurable (bcap c) :=
    (Complex.measurable_ofReal.comp (hηmeas c)).mul hb
  have hbcCap (c : Sphere (n+2)) (hc : c ∈ S) :
      ∀ w, bcap c w ≠ 0 → ‖(w : Space (n+2))-(c : Space (n+2))‖ ≤ δ := by
    intro w hw
    apply hηcap c hc w
    intro hz
    exact hw (by simp [bcap,hz])
  have hbcNorm (c : Sphere (n+2)) (hc : c ∈ S) (w : Sphere (n+2)) :
      ‖bcap c w‖ ≤ M := by
    have he := hηnorm c hc w
    calc
      _ = |η c w| * ‖b w‖ := by simp only [bcap,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      _ ≤ 1*‖b w‖ := mul_le_mul_of_nonneg_right
        (by simpa only [abs_of_nonneg he.1] using he.2) (norm_nonneg _)
      _ ≤ M := by simpa only [one_mul] using hM w
  have hbcSmooth (c : Sphere (n+2))
      (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (y : Space n) (hy : ‖y‖ ≤ 1) :
      ContDiff ℝ ∞ (rotatedChartAmplitude e (bcap c) y) :=
    (hηsmooth c e y).mul (hsmooth e y hy)
  let F : Sphere (n+2) → ℂ := fun w =>
    Complex.exp (Complex.I*(Λ : ℂ)*(inner ℝ (w : Space (n+2)) v : ℂ))
  have hFm : Measurable F := by dsimp [F]; fun_prop
  have hFnorm (w : Sphere (n+2)) : ‖F w‖ = 1 := by
    simp only [F,Complex.norm_exp,Complex.mul_re,Complex.mul_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,
      sub_zero,Real.exp_zero]
  have hbcInt (c : Sphere (n+2)) (hc : c ∈ S) :
      Integrable (fun w => F w*bcap c w) (sphereMeasure (n+2)) :=
    Integrable.of_bound (hFm.mul (hbcMeas c)).aestronglyMeasurable M
      (Filter.Eventually.of_forall (fun w => by
        simpa only [norm_mul,hFnorm,one_mul] using hbcNorm c hc w))
  have hbcEst (c : Sphere (n+2)) (hc : c ∈ S) :
      ‖∫ w, F w*bcap c w ∂sphereMeasure (n+2)‖ ≤
        A*(2^m*H*C)*((q*D)/(Λ*(τ/4)))^m := by
    by_cases hz : ∀ w, bcap c w = 0
    · simp only [hz,mul_zero,integral_zero,norm_zero]
      positivity
    · obtain ⟨z,hz⟩ := not_forall.mp hz
      have hbz : b z ≠ 0 := by
        intro hh
        exact hz (by simp only [bcap,hh,mul_zero])
      have hbad := offPole_center_gap v hv c z hε hδε (hbcCap c hc z hz) (hgap z hbz)
      obtain ⟨e,he,heEst⟩ := hestimate c v τ δ (sphere_norm c) hτ hδ.le hδsmall hbad
      have hcap : ∀ w, bcap c w ≠ 0 →
          ‖(w : Space (n+2))-e (chartPole n)‖ ≤ δ := by
        simpa only [he] using hbcCap c hc
      have hsupport := (cap_amplitude_chart_support e (bcap c) hδ.le hδsmall hcap).2.2
      apply heEst v (bcap c) (hbcMeas c) (hbcCap c hc) (hbcSmooth c e)
        M (2^m*H*C) (q*D) Λ (by positivity) hqD hΛ (hbcNorm c hc)
        (by simpa only [hv] using hDτ) ?_ ?_
      · simp only [sub_self,norm_zero,hv,mul_one,zero_add]
        dsimp [τ]
        linarith
      · intro k hk y hy u hu
        have hui := hsupport y hu
        have hbound := PlanarFalconer.complex_product_derivative_bound
          (hηsmooth c e y) (hsmooth e y hy) hH hC hqD0 k u
          (fun j hj => (hηder c e y hy u hui j (hj.trans hk)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) hDδ j) hH))
          (fun j hj => (hder e y hy j (hj.trans hk) u hui).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD0 hDb j) hC))
        apply hbound.trans
        change (2 : ℝ)^k*H*C*(q*D)^k ≤ (2^m*H*C)*(q*D)^k
        gcongr
        norm_num
  have hsplit (w : Sphere (n+2)) : F w*b w = ∑ c ∈ S, F w*bcap c w := by
    have hs : (∑ c ∈ S, (η c w : ℂ)) = 1 := by exact_mod_cast hηsum w
    calc
      _ = (F w*(∑ c ∈ S, (η c w : ℂ)))*b w := by rw [hs,mul_one]
      _ = ∑ c ∈ S, F w*((η c w : ℂ)*b w) := by
        rw [Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro c _
        ring
      _ = _ := rfl
  change ‖∫ w, F w*b w ∂sphereMeasure (n+2)‖ ≤ _
  simp_rw [hsplit]
  rw [integral_finsetSum S hbcInt]
  calc
    _ ≤ ∑ c ∈ S, ‖∫ w, F w*bcap c w ∂sphereMeasure (n+2)‖ := norm_sum_le _ _
    _ ≤ ∑ _c ∈ S, A*(2^m*H*C)*((q*D)/(Λ*(τ/4)))^m :=
      Finset.sum_le_sum hbcEst
    _ = (S.card : ℝ)*(A*(2^m*H*C)*((q*D)/(Λ*(τ/4)))^m) := by
      rw [Finset.sum_const,nsmul_eq_mul]
    _ = _ := by
      have hr : (q*D)/(Λ*(τ/4)) = (q/(τ/4))*(D/Λ) := by ring
      rw [hr,mul_pow]
      ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem offPoleLocalizedAmbient_contDiff {d : ℕ} (e : Sphere d) {B : Space d → ℂ}
    (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (offPoleLocalizedAmbient e B) :=
  (Complex.ofRealCLM.contDiff.comp (offPoleCutoff_contDiff e)).mul hB
theorem offPoleLocalizedAmbient_eq {d : ℕ} (e : Sphere d) (B : Space d → ℂ) :
    offPoleLocalizedAmbient e B = B-poleLocalizedAmbient e B-
      poleLocalizedAmbient (oppositePole e) B := by
  funext x
  simp only [offPoleLocalizedAmbient,offPoleCutoff,poleLocalizedAmbient,Pi.sub_apply,
    Complex.ofReal_sub,Complex.ofReal_one]
  ring
theorem offPoleLocalizedAmbient_scaled_budget (d r : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (e : Sphere d) (B : Space d → ℂ),
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ j ≤ r, ∀ w : Sphere d, ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ k ≤ r, ∀ w : Sphere d,
        ‖iteratedFDeriv ℝ k (offPoleLocalizedAmbient e B) w‖ ≤ L*C*D^k := by
  choose A hA hAb using fun k => poleLocalizedAmbient_uniform_budget d k
  let H := ∑ k ∈ Finset.range (r+1), A k
  have hH : 0 ≤ H := Finset.sum_nonneg (fun k _ => hA k)
  refine ⟨1+2*H,by positivity,?_⟩
  intro e B hB C D hC hD hb k hk w
  have hp := poleLocalizedAmbient_contDiff e hB
  have hm := poleLocalizedAmbient_contDiff (oppositePole e) hB
  rw [offPoleLocalizedAmbient_eq,
    iteratedFDeriv_sub_apply (i := k) (f := B-poleLocalizedAmbient e B)
      (g := poleLocalizedAmbient (oppositePole e) B) ((hB.sub hp).contDiffAt.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top | exact le_top))
      (hm.contDiffAt.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top | exact le_top)),
    iteratedFDeriv_sub_apply (i := k) (f := B) (g := poleLocalizedAmbient e B)
      (hB.contDiffAt.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top | exact le_top)) (hp.contDiffAt.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top | exact le_top))]
  have hbp := hAb k e B hB C D hC hD (fun j hj => hb j (hj.trans hk)) k le_rfl w
  have hbm := hAb k (oppositePole e) B hB C D hC hD
    (fun j hj => hb j (hj.trans hk)) k le_rfl w
  have hAH : A k ≤ H := Finset.single_le_sum (fun k _ => hA k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hpow : 0 ≤ D^k := pow_nonneg (zero_le_one.trans hD) k
  calc
    _ ≤ (‖iteratedFDeriv ℝ k B w‖+
        ‖iteratedFDeriv ℝ k (poleLocalizedAmbient e B) w‖)+
        ‖iteratedFDeriv ℝ k (poleLocalizedAmbient (oppositePole e) B) w‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (C*D^k+A k*C*D^k)+A k*C*D^k := by gcongr; exact hb k hk w
    _ ≤ (C*D^k+H*C*D^k)+H*C*D^k := by gcongr
    _ = _ := by ring
theorem sphere_offPole_decay_of_ambient_bounds (hpublished : PublishedGnomonicSurface)
    (n M : ℕ) (hn : 1 ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (e : Sphere (n+2)) (B : Space (n+2) → ℂ),
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ j ≤ M, ∀ w : Sphere (n+2), ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ Λ : ℝ, 0 < Λ →
      ‖sphereOscillation Λ e (fun w => offPoleLocalizedAmbient e B w)‖ ≤
        A*C*(D/Λ)^M := by
  obtain ⟨A,hA,hdecay⟩ := sphere_offPole_decay hpublished n M hn (ε := 1/16) (by norm_num)
  obtain ⟨L,hL,hLb⟩ := offPoleLocalizedAmbient_scaled_budget (n+2) M
  obtain ⟨H,hH,hHb⟩ := ambient_symbol_rotated_chart_budget n M
  refine ⟨A*H*L,by positivity,?_⟩
  intro e B hB C D hC hD hb Λ hΛ
  let F := offPoleLocalizedAmbient e B
  have hF : ContDiff ℝ ∞ F := offPoleLocalizedAmbient_contDiff e hB
  have hder : ∀ j ≤ M, ∀ w : Sphere (n+2),
      ‖iteratedFDeriv ℝ j F w‖ ≤ (L*C)*D^j := by
    intro j hj w
    exact (hLb e B hB C D hC hD hb j hj w).trans_eq (by ring)
  have hFb : ∀ w : Sphere (n+2), ‖F w‖ ≤ L*C := by
    intro w
    simpa only [norm_iteratedFDeriv_zero,pow_zero,mul_one] using hder 0 (Nat.zero_le _) w
  have hh := hdecay e (fun w => F w) (sphere_norm e)
    (hF.continuous.measurable.comp continuous_subtype_val.measurable)
    (fun w hw => offPoleCutoff_gap e w (by
      intro hz
      exact hw (by simp only [F,offPoleLocalizedAmbient,hz,Complex.ofReal_zero,zero_mul])))
    (fun T y _ => ambient_symbol_chart_smooth T F hF y)
    (L*C) (H*(L*C)) D Λ (by positivity) hD hΛ hFb
    (fun T y hy k hk u hu => hHb F hF (L*C) D (by positivity) hD hder T y hy u hu k hk)
  exact hh.trans_eq (by ring)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff Topology
theorem antipodalConjugate_contDiff {d : ℕ} {B : Space d → ℂ}
    (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (antipodalConjugate B) :=
  Complex.conjCLE.contDiff.comp (hB.comp contDiff_id.neg)
theorem antipodalConjugate_derivative_norm {d : ℕ} (B : Space d → ℂ)
    (k : ℕ) (x : Space d) :
    ‖iteratedFDeriv ℝ k (antipodalConjugate B) x‖ = ‖iteratedFDeriv ℝ k B (-x)‖ := by
  change ‖iteratedFDeriv ℝ k (Complex.conjLIE ∘
    (B ∘ LinearIsometryEquiv.neg ℝ (E := Space d))) x‖ = _
  rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left,
    (LinearIsometryEquiv.neg ℝ (E := Space d)).norm_iteratedFDeriv_comp_right]
  rfl
theorem sphere_phase_norm {d : ℕ} (Λ : ℝ) (e w : Sphere d) :
    ‖Complex.exp (Complex.I*(Λ : ℂ)*(inner ℝ (w : Space d) (e : Space d) : ℂ))‖ = 1 := by
  simp only [Complex.norm_exp,Complex.mul_re,Complex.mul_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,
    sub_zero,Real.exp_zero]
theorem sphereOscillation_integrable {d : ℕ} (Λ : ℝ) (e : Sphere d)
    {B : Space d → ℂ} (hB : ContDiff ℝ ∞ B) :
    Integrable (fun w : Sphere d =>
      Complex.exp (Complex.I*(Λ : ℂ)*(inner ℝ (w : Space d) (e : Space d) : ℂ))*B w)
        (sphereMeasure d) := by
  obtain ⟨C,hC⟩ := (isCompact_sphere (0 : Space d) 1).exists_bound_of_continuousOn
    hB.continuous.continuousOn
  apply Integrable.of_bound (by fun_prop) C
  filter_upwards with w
  simpa only [norm_mul,sphere_phase_norm,one_mul] using hC w w.property
theorem sphereOscillation_pole_partition {d : ℕ} (Λ : ℝ) (e : Sphere d)
    {B : Space d → ℂ} (hB : ContDiff ℝ ∞ B) :
    sphereOscillation Λ e (fun w => B w) =
      (sphereOscillation Λ e (fun w => poleLocalizedAmbient e B w)+
        sphereOscillation Λ e (fun w => poleLocalizedAmbient (oppositePole e) B w))+
      sphereOscillation Λ e (fun w => offPoleLocalizedAmbient e B w) := by
  let F : Sphere d → ℂ := fun w =>
    Complex.exp (Complex.I*(Λ : ℂ)*(inner ℝ (w : Space d) (e : Space d) : ℂ))
  have hfun : (fun w : Sphere d => F w*B w) = fun w =>
      (F w*poleLocalizedAmbient e B w+F w*poleLocalizedAmbient (oppositePole e) B w)+
        F w*offPoleLocalizedAmbient e B w := by
    funext w
    simp only [poleLocalizedAmbient,offPoleLocalizedAmbient,offPoleCutoff,
      Complex.ofReal_sub,Complex.ofReal_one]
    ring
  have hp := sphereOscillation_integrable Λ e (poleLocalizedAmbient_contDiff e hB)
  have hm := sphereOscillation_integrable Λ e (poleLocalizedAmbient_contDiff (oppositePole e) hB)
  have ho := sphereOscillation_integrable Λ e (offPoleLocalizedAmbient_contDiff e hB)
  change (∫ w, F w*B w ∂sphereMeasure d) = _
  rw [hfun]
  calc
    _ = (∫ w, F w*poleLocalizedAmbient e B w+F w*poleLocalizedAmbient (oppositePole e) B w
          ∂sphereMeasure d)+(∫ w, F w*offPoleLocalizedAmbient e B w ∂sphereMeasure d) :=
      integral_add (hp.add hm) ho
    _ = _ := congrArg (fun z => z+(∫ w, F w*offPoleLocalizedAmbient e B w ∂sphereMeasure d))
      (integral_add hp hm)
theorem sphere_stationary_phase_norm (Λ : ℝ) : ‖Complex.exp (Complex.I*(Λ : ℂ))‖ = 1 := by
  simp only [Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,Real.exp_zero]
theorem remove_outgoing_phase (Λ : ℝ) (p I S : ℂ) :
    ‖p*I-Complex.exp (Complex.I*(Λ : ℂ))*S‖ =
      ‖p*Complex.exp (-(Complex.I*(Λ : ℂ)))*I-S‖ := by
  let z := Complex.exp (Complex.I*(Λ : ℂ))
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have he : z*(p*z⁻¹*I-S) = p*I-z*S := by field_simp
  rw [Complex.exp_neg]
  change ‖p*I-z*S‖ = ‖p*z⁻¹*I-S‖
  rw [← he,norm_mul,sphere_stationary_phase_norm,one_mul]
theorem stationary_offPole_scale (m J : ℕ) {D Λ : ℝ} (hD : 1 ≤ D) (hΛ : 1 ≤ Λ) :
    Λ^(((m+2 : ℕ) : ℝ)/2)*(D/Λ)^(J+(m+2)+1) ≤
      Λ^(-(J : ℝ))*D^(2*J+(m+2)+1) := by
  have hΛp : 0 < Λ := zero_lt_one.trans_le hΛ
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hpow : Λ^(((m+2 : ℕ) : ℝ)/2)*(D/Λ)^(J+(m+2)+1) =
      Λ^(((m+2 : ℕ) : ℝ)/2-((J+(m+2)+1 : ℕ) : ℝ))*D^(J+(m+2)+1) := by
    rw [div_pow,div_eq_mul_inv (D^(J+(m+2)+1)) (Λ^(J+(m+2)+1)),
      ← Real.rpow_natCast Λ (J+(m+2)+1),
      ← Real.rpow_neg hΛp.le]
    rw [show Λ^(((m+2 : ℕ) : ℝ)/2)*
        (D^(J+(m+2)+1)*Λ^(-((J+(m+2)+1 : ℕ) : ℝ))) =
      (Λ^(((m+2 : ℕ) : ℝ)/2)*Λ^(-((J+(m+2)+1 : ℕ) : ℝ)))*D^(J+(m+2)+1) by ring,
      ← Real.rpow_add hΛp]
    congr 1
  rw [hpow]
  apply mul_le_mul
  · apply Real.rpow_le_rpow_of_exponent_le hΛ
    push_cast
    linarith
  · exact pow_le_pow_right₀ hD (by omega)
  · exact pow_nonneg hD0 _
  · exact (Real.rpow_pos_of_pos hΛp _).le
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
theorem sphere_stationary_expansion
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m J : ℕ) (hJ : 1 ≤ J) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (e : Sphere (m+3)) (B : Space (m+3) → ℂ),
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ j ≤ 2*J+(m+2)+1, ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ Λ : ℝ, 1 ≤ Λ →
      ‖((Λ^(((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ)*sphereOscillation Λ e (fun w => B w) -
        (Complex.exp (Complex.I*(Λ : ℂ))*directStationarySum m J Λ B e +
          star (Complex.exp (Complex.I*(Λ : ℂ))*
            directStationarySum m J Λ (antipodalConjugate B) e))‖ ≤
        A*Λ^(-(J : ℝ))*C*D^(2*J+(m+2)+1) := by
  obtain ⟨A,hA,hpole⟩ := pole_stationary_remainder_of_ambient_bounds
    hgnomonic hquadratic m J hJ
  obtain ⟨O,hO,hoff⟩ := sphere_offPole_decay_of_ambient_bounds
    hgnomonic (m+1) (J+(m+2)+1) (by omega)
  refine ⟨2*A+O,by positivity,?_⟩
  intro e B hB C D hC hD hb Λ hΛ
  let p : ℂ := ((Λ^(((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ)
  let z := Complex.exp (Complex.I*(Λ : ℂ))
  let Ip := sphereOscillation Λ e (fun w => poleLocalizedAmbient e B w)
  let Im := sphereOscillation Λ e (fun w => poleLocalizedAmbient (oppositePole e) B w)
  let Io := sphereOscillation Λ e (fun w => offPoleLocalizedAmbient e B w)
  let Sp := z*directStationarySum m J Λ B e
  let Sm := star (z*directStationarySum m J Λ (antipodalConjugate B) e)
  let T := Λ^(-(J : ℝ))*C*D^(2*J+(m+2)+1)
  have hp : ‖p*Ip-Sp‖ ≤ A*T := by
    rw [show A*T = A*Λ^(-(J : ℝ))*C*D^(2*J+(m+2)+1) by dsimp [T]; ring]
    simpa only [p,Ip,Sp,z,directStationarySum,remove_outgoing_phase] using
      hpole e B hB C D hC hD hb Λ hΛ
  have hanti : ContDiff ℝ ∞ (antipodalConjugate B) := antipodalConjugate_contDiff hB
  have hab : ∀ j ≤ 2*J+(m+2)+1, ∀ w : Sphere (m+3),
      ‖iteratedFDeriv ℝ j (antipodalConjugate B) w‖ ≤ C*D^j := by
    intro j hj w
    rw [antipodalConjugate_derivative_norm]
    exact hb j hj (oppositePole w)
  have hpa : ‖p*sphereOscillation Λ e
      (fun w => poleLocalizedAmbient e (antipodalConjugate B) w)-
        z*directStationarySum m J Λ (antipodalConjugate B) e‖ ≤ A*T := by
    rw [show A*T = A*Λ^(-(J : ℝ))*C*D^(2*J+(m+2)+1) by dsimp [T]; ring]
    simpa only [p,z,directStationarySum,remove_outgoing_phase] using
      hpole e (antipodalConjugate B) hanti C D hC hD hab Λ hΛ
  have hm : ‖p*Im-Sm‖ ≤ A*T := by
    have hpstar : star p = p := by
      change (starRingEnd ℂ) ((Λ^(((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ) = _
      exact Complex.conj_ofReal _
    have he : p*Im-Sm = star (p*sphereOscillation Λ e
        (fun w => poleLocalizedAmbient e (antipodalConjugate B) w)-
          z*directStationarySum m J Λ (antipodalConjugate B) e) := by
      dsimp only [Im,Sm]
      simp only [poleLocalized_opposite_oscillation,star_sub,star_mul',hpstar]
      rfl
    rw [he,norm_star]
    exact hpa
  have hΛp : 0 < Λ := zero_lt_one.trans_le hΛ
  have hpr : 0 < Λ^(((m+2 : ℕ) : ℝ)/2) := Real.rpow_pos_of_pos hΛp _
  have ho : ‖p*Io‖ ≤ O*T := by
    have hod := hoff e B hB C D hC hD
      (fun j hj => hb j (by omega)) Λ hΛp
    rw [norm_mul,show ‖p‖ = Λ^(((m+2 : ℕ) : ℝ)/2) by
      simp only [p,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpr]]
    apply (mul_le_mul_of_nonneg_left hod hpr.le).trans
    calc
      _ = O*C*(Λ^(((m+2 : ℕ) : ℝ)/2)*(D/Λ)^(J+(m+2)+1)) := by ring
      _ ≤ O*C*(Λ^(-(J : ℝ))*D^(2*J+(m+2)+1)) :=
        mul_le_mul_of_nonneg_left (stationary_offPole_scale m J hD hΛ) (mul_nonneg hO hC)
      _ = O*T := by dsimp [T]; ring
  have hsplit : p*sphereOscillation Λ e (fun w => B w)-(Sp+Sm) =
      (p*Ip-Sp)+(p*Im-Sm)+p*Io := by
    rw [sphereOscillation_pole_partition Λ e hB]
    dsimp [Ip,Im,Io]
    ring
  change ‖p*sphereOscillation Λ e (fun w => B w)-(Sp+Sm)‖ ≤ _
  rw [hsplit]
  calc
    _ ≤ (‖p*Ip-Sp‖+‖p*Im-Sm‖)+‖p*Io‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (A*T+A*T)+O*T := add_le_add (add_le_add hp hm) ho
    _ = _ := by dsimp [T]; ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem sphere_stationary_expansion_unscaled
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m J : ℕ) (hJ : 1 ≤ J) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (e : Sphere (m+3)) (B : Space (m+3) → ℂ),
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ j ≤ 2*J+(m+2)+1, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ Λ : ℝ, 1 ≤ Λ →
      ‖sphereOscillation Λ e (fun w => B w)-stationarySphereApprox m J Λ B e‖ ≤
        A*Λ^(-(J : ℝ)-((m+2 : ℕ) : ℝ)/2)*C*D^(2*J+(m+2)+1) := by
  obtain ⟨A,hA,hAb⟩ := sphere_stationary_expansion hgnomonic hquadratic m J hJ
  refine ⟨A,hA,?_⟩
  intro e B hB C D hC hD hb Λ hΛ
  have hΛp : 0 < Λ := zero_lt_one.trans_le hΛ
  let p : ℂ := ((Λ^(((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ)
  let q : ℂ := ((Λ^(-(((m+2 : ℕ) : ℝ)/2)) : ℝ) : ℂ)
  let S := Complex.exp (Complex.I*(Λ : ℂ))*directStationarySum m J Λ B e+
    star (Complex.exp (Complex.I*(Λ : ℂ))*directStationarySum m J Λ (antipodalConjugate B) e)
  have hqp : q*p = 1 := by
    dsimp only [p,q]
    rw [← Complex.ofReal_mul,← Real.rpow_add hΛp,neg_add_cancel,Real.rpow_zero,Complex.ofReal_one]
  have he : sphereOscillation Λ e (fun w => B w)-stationarySphereApprox m J Λ B e =
      q*(p*sphereOscillation Λ e (fun w => B w)-S) := by
    rw [mul_sub,← mul_assoc,hqp,one_mul]
    rfl
  rw [he,norm_mul]
  have hq : ‖q‖ = Λ^(-(((m+2 : ℕ) : ℝ)/2)) := by
    dsimp only [q]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hΛp _)]
  rw [hq]
  apply (mul_le_mul_of_nonneg_left (hAb e B hB C D hC hD hb Λ hΛ)
    (Real.rpow_pos_of_pos hΛp _).le).trans_eq
  calc
    _ = A*(Λ^(-(((m+2 : ℕ) : ℝ)/2))*Λ^(-(J : ℝ)))*C*D^(2*J+(m+2)+1) := by ring
    _ = _ := by
      rw [← Real.rpow_add hΛp,
        show -(((m+2 : ℕ) : ℝ)/2) + -(J : ℝ) = -(J : ℝ)-((m+2 : ℕ) : ℝ)/2 by ring]
theorem sphereOscillation_norm_le_of_bound {d : ℕ} (Λ : ℝ) (e : Sphere d)
    (B : Sphere d → ℂ) {C : ℝ} (hB : ∀ w, ‖B w‖ ≤ C) :
    ‖sphereOscillation Λ e B‖ ≤ C*(sphereMeasure d).real univ := by
  apply norm_integral_le_of_norm_le_const
  filter_upwards with w
  simpa only [norm_mul,sphere_phase_norm,one_mul] using hB w
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
theorem iteratedFDeriv_mul_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f g : V → ℂ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {B C D E : ℝ} (hB : 0 ≤ B) (_hC : 0 ≤ C) (hD : 0 ≤ D) (_hE : 0 ≤ E)
    (t : ℕ) (x : V)
    (hb : ∀ j ≤ t, ‖iteratedFDeriv ℝ j f x‖ ≤ B*D^j)
    (hc : ∀ j ≤ t, ‖iteratedFDeriv ℝ j g x‖ ≤ C*E^j) :
    ‖iteratedFDeriv ℝ t (fun x => f x*g x) x‖ ≤ (B*C)*(D+E)^t := by
  have h := norm_iteratedFDeriv_mul_le hf hg x (WithTop.coe_le_coe.mpr le_top : (t : ℕ∞ω) ≤ ∞)
  apply h.trans
  calc
    _ ≤ ∑ j ∈ Finset.range (t+1), (t.choose j:ℝ)*(B*D^j)*(C*E^(t-j)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjt : j ≤ t := by have := Finset.mem_range.mp hj; omega
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hb j hjt) (Nat.cast_nonneg _))
        (hc (t-j) (Nat.sub_le _ _)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hB (pow_nonneg hD _)))
    _ = (B*C)*(∑ j ∈ Finset.range (t+1), (t.choose j:ℝ)*D^j*E^(t-j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (B*C)*(D+E)^t := by
      congr 1
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro j _
      ring
namespace DescriptorJetSymbol
variable {n K L : ℕ} {F : Finset PolicyDescriptor} {Dq : ℝ}
 theorem ambient_sphere (f : DescriptorJetSymbol n K L F Dq)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (x : Space (n+2)) (w : Sphere (n+2)) :
    f.ambient Q ρ m N σ J i S A x w = f.value Q ρ m N σ J i S A x w := by
  simp only [ambient,value,multiplier,Complex.ofReal_prod,
    normalizedAmbientDescriptorJet_sphere,descriptorJetProduct,id_eq]
  ring
 theorem ambient_smooth (f : DescriptorJetSymbol n K L F Dq)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (x : Space (n+2)) :
    ContDiff ℝ ∞ (f.ambient Q ρ m N σ J i S A x) := by
  apply contDiff_const.mul
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_prod (fun b _ =>
    normalizedAmbientDescriptorJet_contDiff Q ρ m N σ J i b (S b)
      (f.jet b).order (f.jet b).vectors x))).mul f.angular_smooth
end DescriptorJetSymbol
 theorem exists_descriptorJetSymbol_ambient_budget (n K L : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (F : Finset PolicyDescriptor)
      (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
      (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2))),
      (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ Dq Dmask E A : ℝ, 0 ≤ Dq → 1 ≤ Dmask → 0 < A →
      (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ Dmask) →
      (F.card:ℝ)*B*Dmask ≤ E →
      ∀ (f : DescriptorJetSymbol n K L F Dq) (x : Space (n+2)) (t : ℕ), t ≤ L →
      ∀ w : Sphere (n+2),
        ‖iteratedFDeriv ℝ t (f.ambient Q ρ m N σ J i S A x) w‖ ≤
          (B^K*A⁻¹)*(E+Dq)^t := by
  classical
  obtain ⟨B,hB,hjet⟩ := normalizedAmbientJetProduct_uniform_budget (n+2) K L
  refine ⟨B,hB,?_⟩
  intro F Q ρ m N σ J i S hsep Dq Dmask E A hDq hDm hA hscale hE f x t ht w
  let P : Space (n+2) → ℝ := fun z => ∏ b ∈ F,
    normalizedAmbientDescriptorJet Q ρ m N σ J i b (S b)
      (f.jet b).order (f.jet b).vectors x z
  have hP : ContDiff ℝ ∞ P := contDiff_prod (fun b _ =>
    normalizedAmbientDescriptorJet_contDiff Q ρ m N σ J i b (S b)
      (f.jet b).order (f.jet b).vectors x)
  have hPc : ContDiff ℝ ∞ (fun z => (P z : ℂ)) := Complex.ofRealCLM.contDiff.comp hP
  have hE0 : 0 ≤ E := (by positivity : 0 ≤ (F.card:ℝ)*B*Dmask).trans hE
  have hp (j : ℕ) (hj : j ≤ t) :
      ‖iteratedFDeriv ℝ j (fun z => (P z : ℂ)) w‖ ≤ B^K*E^j := by
    have he := Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      (hP.contDiffAt (x := (w:Space (n+2)))) (WithTop.coe_le_coe.mpr le_top : (j:ℕ∞ω) ≤ ∞)
    change ‖iteratedFDeriv ℝ j (Complex.ofRealLI ∘ P) w‖ ≤ _
    rw [he]
    exact (hjet Q ρ m N σ J i F id S (fun b => (f.jet b).order)
      (fun b => (f.jet b).vectors) hsep f.order_le (fun b _ => (f.jet b).norm_vectors)
      Dmask hDm hscale x w j (hj.trans ht)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hE j) (by positivity))
  have hpq := iteratedFDeriv_mul_bound (fun z => (P z : ℂ)) f.angular hPc f.angular_smooth
    (by positivity : 0 ≤ B^K) (by norm_num : (0:ℝ) ≤ 1) hE0 hDq t (w:Space (n+2)) hp
    (fun j hj => by simpa only [one_mul] using f.angular_derivative j (hj.trans ht) w)
  have hq : ContDiff ℝ ∞ (fun z => (P z : ℂ)*f.angular z) := hPc.mul f.angular_smooth
  change ‖iteratedFDeriv ℝ t (fun z => (f.spatial x*(A⁻¹:ℝ)) •
    ((P z : ℂ)*f.angular z)) w‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hq.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top | exact le_top)).contDiffAt,norm_smul]
  have hs : ‖f.spatial x*(A⁻¹:ℝ)‖ ≤ A⁻¹ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hA)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (f.spatial_bound x) (inv_pos.mpr hA).le
  apply (mul_le_mul hs hpq (norm_nonneg _) (inv_pos.mpr hA).le).trans_eq
  ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped Topology
theorem prepared_direction_opposite_far (m : ℕ) (e : Sphere (m+3))
    (he : ‖(e : Space (m+3))-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8) :
    1/4 < ‖-(e : Space (m+3))-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ := by
  let p : Space (m+3) := gnomonicChart (0 : Space (m+2))
  have htwo : ‖(p-(e : Space (m+3)))+((e : Space (m+3))+p)‖ = 2 := by
    have heq : (p-(e : Space (m+3)))+((e : Space (m+3))+p) = (2 : ℝ) • p := by module
    rw [heq,norm_smul]
    change ‖(2 : ℝ)‖*‖(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ = 2
    rw [sphere_norm]
    norm_num
  have ht := norm_add_le (p-(e : Space (m+3))) ((e : Space (m+3))+p)
  rw [htwo,norm_sub_rev p (e : Space (m+3))] at ht
  have hn : ‖-(e : Space (m+3))-p‖ = ‖(e : Space (m+3))+p‖ := by
    rw [show -(e : Space (m+3))-p = -((e : Space (m+3))+p) by abel,norm_neg]
  change 1/4 < ‖-(e : Space (m+3))-p‖
  rw [hn]
  change ‖(e : Space (m+3))-p‖ ≤ 1/8 at he
  linarith
theorem localInverseAmplitude_antipodal_coefficient_zero (m j h : ℕ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3))
    (he : ‖(e : Space (m+3))-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8) :
    actualStationaryCoefficient m h (antipodalConjugate (localInverseAmplitude m B j)) e = 0 := by
  have hfar := prepared_direction_opposite_far m e he
  have hout : -(e : Space (m+3)) ∉ tsupport (localInverseAmplitude m B j) := by
    intro hm
    have hc := localInverseAmplitude_tsupport m j B hm
    rw [stationaryPatchMask_support,Metric.mem_closedBall,dist_eq_norm] at hc
    exact (not_le.mpr hfar) hc
  have hz := notMem_tsupport_iff_eventuallyEq.mp hout
  have hneg : Filter.Tendsto (fun x : Space (m+3) => -x)
      (𝓝 (e : Space (m+3))) (𝓝 (-(e : Space (m+3)))) :=
    continuous_neg.continuousAt
  have heq : antipodalConjugate (localInverseAmplitude m B j) =ᶠ[𝓝 (e : Space (m+3))]
      (fun _ => 0) := by
    filter_upwards [hz.comp_tendsto hneg] with x hx
    change localInverseAmplitude m B j (-x) = 0 at hx
    simp only [antipodalConjugate,hx,star_zero]
  rw [actualStationaryCoefficient_local m h e heq]
  exact actualStationaryCoefficient_zero_amplitude m h e
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff Topology
theorem actualStationaryCoefficient_uniform_budget (m j r : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ B : Space (m+3) → ℂ,
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ l ≤ r+2*j, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ l B w‖ ≤ C*D^l) →
      ∀ k ≤ r, ∀ e : Space (m+3),
        ‖e-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/4 →
        ‖iteratedFDeriv ℝ k (actualStationaryCoefficient m j B) e‖ ≤ A*C*D^(r+2*j) := by
  obtain ⟨H,hH,hHb⟩ := joint_stationary_amplitude_budget m (r+2*j)
  let a := ‖sphereStationaryConstant (m+2) /
    ((2*Complex.I)^j * (j.factorial : ℂ))‖ * ((m+2 : ℕ) : ℝ)^j
  have ha : 0 ≤ a := mul_nonneg (norm_nonneg _) (pow_nonneg (by positivity) _)
  refine ⟨a*H,mul_nonneg ha hH,?_⟩
  intro B hB C D hC hD hder k hk e he
  have heK : (e,(0 : Space (m+2))) ∈ jointStationaryCompact m := by
    constructor
    · simpa only [mem_closedBall,dist_eq_norm] using he
    · simp
  have hb := quadraticJetCoefficient_derivative_bound_on
    (jointStationaryRegion_isOpen m)
    (fun z hz => (unmaskedStationaryAmplitude_contDiffAt_region m hB hz).contDiffWithinAt)
    j k (jointStationaryCompact_subset m heK)
  change ‖iteratedFDeriv ℝ k (actualStationaryCoefficient m j B) e‖ ≤ _ at hb
  have hh := hHb B hB C D hC hD hder (k+2*j) (by omega) (e,0) heK
  apply (hb.trans (mul_le_mul_of_nonneg_left hh ha)).trans_eq
  dsimp [a]
  ring
theorem stationaryPatchMask_uniform_budget (m r : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ k ≤ r, ∀ x : Space (m+3),
      ‖iteratedFDeriv ℝ k (fun x => (stationaryPatchMask m x : ℂ)) x‖ ≤ Q := by
  choose P hP hPb using fun j => capBump_ambient_derivatives (m+3) j
  let Q := ∑ j ∈ Finset.range (r+1), P j*(4 : ℝ)^j
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun j _ =>
    mul_nonneg (hP j) (pow_nonneg (by norm_num) j))
  refine ⟨Q,hQ,?_⟩
  intro k hk x
  have hn := Complex.ofRealLI.norm_iteratedFDeriv_comp_left
    ((stationaryPatchMask_contDiff m).contDiffAt (x := x))
    (show (k : ℕ∞ω) ≤ ∞ by exact WithTop.coe_le_coe.mpr le_top)
  change ‖iteratedFDeriv ℝ k (Complex.ofRealLI ∘ stationaryPatchMask m) x‖ ≤ _
  rw [hn]
  apply (hPb k (1/4) (by norm_num) (gnomonicChart (0 : Space (m+2))) x).trans
  simp only [one_div,inv_inv]
  exact Finset.single_le_sum (fun j _ => mul_nonneg (hP j) (pow_nonneg (by norm_num) j))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
theorem maskedStationaryCoefficient_uniform_budget (m j r : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ B : Space (m+3) → ℂ,
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ l ≤ r+2*j, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ l B w‖ ≤ C*D^l) →
      ∀ k ≤ r, ∀ x : Space (m+3),
        ‖iteratedFDeriv ℝ k (maskedStationaryCoefficient m j B) x‖ ≤ A*C*D^(r+2*j) := by
  obtain ⟨H,hH,hHb⟩ := actualStationaryCoefficient_uniform_budget m j r
  obtain ⟨Q,hQ,hQb⟩ := stationaryPatchMask_uniform_budget m r
  refine ⟨2^r*Q*H,by positivity,?_⟩
  intro B hB C D hC hD hder k hk x
  by_cases hx : x ∈ tsupport (stationaryPatchMask m)
  · have he : ‖x-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/4 := by
      simpa only [stationaryPatchMask_support,mem_closedBall,dist_eq_norm] using hx
    have hE : 0 ≤ H*C*D^(r+2*j) := by positivity
    have hh := mixed_product_uniform_bound_at
      ((Complex.ofRealCLM.contDiff.comp (stationaryPatchMask_contDiff m)).contDiffAt)
      (actualStationaryCoefficient_contDiffAt m j hB (stationary_patch_ne_antipode m he))
      hQ hE k (fun l hl => hQb l (hl.trans hk) x)
      (fun l hl => hHb B hB C D hC hD hder l (hl.trans hk) x he)
    change ‖iteratedFDeriv ℝ k (fun y => (stationaryPatchMask m y : ℂ)*
      actualStationaryCoefficient m j B y) x‖ ≤ _
    apply hh.trans
    calc
      _ ≤ 2^r*Q*(H*C*D^(r+2*j)) := by gcongr; norm_num
      _ = _ := by ring
  · have he : maskedStationaryCoefficient m j B =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      change stationaryPatchMask m y = (0 : ℝ) at hy
      simp only [maskedStationaryCoefficient,hy,Complex.ofReal_zero,zero_mul]
    have hz : iteratedFDeriv ℝ k (maskedStationaryCoefficient m j B) x = 0 := by
      simpa using (he.iteratedFDeriv ℝ k).self_of_nhds
    rw [hz,norm_zero]
    positivity
theorem maskedStationaryCoefficient_scaled_budget (m j r : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ B : Space (m+3) → ℂ,
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ l ≤ r+2*j, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ l B w‖ ≤ C*D^l) →
      ∀ k ≤ r, ∀ x : Space (m+3),
        ‖iteratedFDeriv ℝ k (maskedStationaryCoefficient m j B) x‖ ≤ A*C*D^(k+2*j) := by
  choose A hA hAb using fun k => maskedStationaryCoefficient_uniform_budget m j k
  let H := ∑ k ∈ Finset.range (r+1), A k
  have hH : 0 ≤ H := Finset.sum_nonneg (fun k _ => hA k)
  refine ⟨H,hH,?_⟩
  intro B hB C D hC hD hder k hk x
  have hh := hAb k B hB C D hC hD
    (fun l hl => hder l (by omega)) k le_rfl x
  have hAH : A k ≤ H := Finset.single_le_sum (fun k _ => hA k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hAH hC) (pow_nonneg (zero_le_one.trans hD) _))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
theorem localInverseAmplitude_zero_budget (m r : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ B : Space (m+3) → ℂ,
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ l ≤ r, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ l B w‖ ≤ C*D^l) →
      ∀ k ≤ r, ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ k (localInverseAmplitude m B 0) w‖ ≤ A*C*D^k := by
  choose A hA hAb using fun k => poleLocalizedAmbient_uniform_budget (m+3) k
  let H := ∑ k ∈ Finset.range (r+1), A k
  have hH : 0 ≤ H := Finset.sum_nonneg (fun k _ => hA k)
  let c := (sphereStationaryConstant (m+2))⁻¹
  refine ⟨‖c‖*H,mul_nonneg (norm_nonneg _) hH,?_⟩
  intro B hB C D hC hD hb k hk w
  let e := gnomonicChart (0 : Space (m+2))
  have he : localInverseAmplitude m B 0 = c • poleLocalizedAmbient e B := by
    funext x
    simp only [localInverseAmplitude,Pi.smul_apply,smul_eq_mul,poleLocalizedAmbient,
      stationaryPatchMask,c,e]
    ring
  rw [he,iteratedFDeriv_const_smul_apply
    ((poleLocalizedAmbient_contDiff e hB).contDiffAt.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top | exact le_top)),norm_smul]
  have hh := hAb k e B hB C D hC hD (fun l hl => hb l (hl.trans hk)) k le_rfl w
  have hAH : A k ≤ H := Finset.single_le_sum (fun k _ => hA k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  apply (mul_le_mul_of_nonneg_left hh (norm_nonneg c)).trans
  calc
    _ ≤ ‖c‖*(H*C*D^k) := by gcongr
    _ = _ := by ring
theorem localInverseAmplitude_scaled_budget (m j r : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ B : Space (m+3) → ℂ,
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ l ≤ r+2*j, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ l B w‖ ≤ C*D^l) →
      ∀ k ≤ r, ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ k (localInverseAmplitude m B j) w‖ ≤ A*C*D^(k+2*j) := by
  induction j using Nat.strong_induction_on generalizing r with
  | h j ih =>
    cases j with
    | zero => simpa using localInverseAmplitude_zero_budget m r
    | succ j =>
      choose A hA hAb using fun h : ℕ =>
        ih (j-h) (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_self j)) (r+2*(h+1))
      choose M hM hMb using fun h : ℕ => maskedStationaryCoefficient_scaled_budget m (h+1) r
      let S := ∑ h ∈ Finset.range (j+1), M h*A h
      have hS : 0 ≤ S := Finset.sum_nonneg (fun h _ => mul_nonneg (hM h) (hA h))
      let c := (sphereStationaryConstant (m+2))⁻¹
      refine ⟨‖c‖*S,mul_nonneg (norm_nonneg _) hS,?_⟩
      intro B hB C D hC hD hb k hk w
      let F : Space (m+3) → ℂ := fun x => ∑ h ∈ Finset.range (j+1),
        maskedStationaryCoefficient m (h+1) (localInverseAmplitude m B (j-h)) x
      have hF : ContDiff ℝ ∞ F := ContDiff.sum (fun h _ =>
        maskedStationaryCoefficient_contDiff m (h+1) (localInverseAmplitude_contDiff m hB (j-h)))
      have he : localInverseAmplitude m B (j+1) = (-c) • F := by
        funext x
        rw [localInverseAmplitude]
        rfl
      rw [he,iteratedFDeriv_const_smul_apply (hF.contDiffAt.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top | exact le_top)),norm_smul,norm_neg]
      have hsum : iteratedFDeriv ℝ k F w = ∑ h ∈ Finset.range (j+1),
          iteratedFDeriv ℝ k
            (maskedStationaryCoefficient m (h+1) (localInverseAmplitude m B (j-h))) w :=
        iteratedFDeriv_fun_sum_apply (fun h _ =>
          ((maskedStationaryCoefficient_contDiff m (h+1)
            (localInverseAmplitude_contDiff m hB (j-h))).of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top | exact le_top)).contDiffAt)
      rw [hsum]
      have hterm (h : ℕ) (hh : h ∈ Finset.range (j+1)) :
          ‖iteratedFDeriv ℝ k
            (maskedStationaryCoefficient m (h+1) (localInverseAmplitude m B (j-h))) w‖ ≤
            M h*A h*C*D^(k+2*(j+1)) := by
        have hhj : h ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hh)
        have hinput := hAb h B hB C D hC hD (fun l hl v => hb l (by omega) v)
        have hC' : 0 ≤ A h*C*D^(2*(j-h)) :=
          mul_nonneg (mul_nonneg (hA h) hC) (pow_nonneg (zero_le_one.trans hD) _)
        have hshift : ∀ l ≤ r+2*(h+1), ∀ v : Sphere (m+3),
            ‖iteratedFDeriv ℝ l (localInverseAmplitude m B (j-h)) v‖ ≤
              (A h*C*D^(2*(j-h)))*D^l := by
          intro l hl v
          apply (hinput l hl v).trans_eq
          rw [pow_add]
          ring
        have hbound := hMb h (localInverseAmplitude m B (j-h))
          (localInverseAmplitude_contDiff m hB (j-h))
          (A h*C*D^(2*(j-h))) D hC' hD hshift k hk w
        apply hbound.trans_eq
        calc
          _ = M h*A h*C*(D^(2*(j-h))*D^(k+2*(h+1))) := by ring
          _ = _ := by
            rw [← pow_add,show 2*(j-h)+(k+2*(h+1)) = k+2*(j+1) by omega]
      have ht := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      apply (mul_le_mul_of_nonneg_left ht (norm_nonneg c)).trans_eq
      have hfactor : (∑ h ∈ Finset.range (j+1), M h*A h*C*D^(k+2*(j+1))) =
          S*C*D^(k+2*(j+1)) := by rw [← Finset.sum_mul,← Finset.sum_mul]
      rw [hfactor]
      ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
theorem stationary_weight_eq (Λ : ℝ) (j : ℕ) :
    ((Λ^(-(j : ℝ)) : ℝ) : ℂ) = ((Λ : ℂ)⁻¹)^j := by
  simp only [Real.rpow_neg_natCast,zpow_neg,zpow_natCast,Complex.ofReal_inv,
    Complex.ofReal_pow,inv_pow]
theorem stationary_weight_mul {Λ : ℝ} (hΛ : 0 < Λ) {J j : ℕ} (hj : j ≤ J) :
    Λ^(-(j : ℝ))*Λ^(-((J-j : ℕ) : ℝ)) = Λ^(-(J : ℝ)) := by
  rw [← Real.rpow_add hΛ,← neg_add,← Nat.cast_add,Nat.add_sub_of_le hj]
theorem inverse_direct_sum (m J : ℕ) (Λ : ℝ) (B : Space (m+3) → ℂ)
    (e : Sphere (m+3))
    (he : ‖(e : Space (m+3))-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8) :
    (∑ j ∈ Finset.range (J+1), ((Λ^(-(j : ℝ)) : ℝ) : ℂ)*
      directStationarySum m (J+1-j) Λ (localInverseAmplitude m B j) e) = B e := by
  simpa only [directStationarySum,stationary_weight_eq] using
    localInverseAmplitude_triangle m J B e (stationaryPatchMask_one m e he) ((Λ : ℂ)⁻¹)
theorem sphere_inverse_expansion
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m J : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (e : Sphere (m+3)),
      ‖(e : Space (m+3))-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8 →
      ∀ B : Space (m+3) → ℂ, ContDiff ℝ ∞ B →
      ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ j ≤ 2*(J+1)+(m+2)+1, ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ Λ : ℝ, 1 ≤ Λ →
      ‖((Λ^(((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ)*inverseSphereSum m J Λ B e -
        Complex.exp (Complex.I*(Λ : ℂ))*B e‖ ≤
        A*Λ^(-((J+1 : ℕ) : ℝ))*C*D^(2*(J+1)+(m+2)+1) := by
  choose F hF hFb using fun k => sphere_stationary_expansion hgnomonic hquadratic m (k+1) (by omega)
  choose U hU hUb using fun j => localInverseAmplitude_scaled_budget m j
    (2*(J-j+1)+(m+2)+1)
  let A := ∑ j ∈ Finset.range (J+1), F (J-j)*U j
  have hA : 0 ≤ A := Finset.sum_nonneg (fun j _ => mul_nonneg (hF (J-j)) (hU j))
  refine ⟨A,hA,?_⟩
  intro e he B hB C D hC hD hb Λ hΛ
  have hΛp : 0 < Λ := zero_lt_one.trans_le hΛ
  let p : ℂ := ((Λ^(((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ)
  let z := Complex.exp (Complex.I*(Λ : ℂ))
  let E : ℕ → ℂ := fun j => ((Λ^(-(j : ℝ)) : ℝ) : ℂ)*
    (p*sphereOscillation Λ e (fun w => localInverseAmplitude m B j w)-
      z*directStationarySum m (J+1-j) Λ (localInverseAmplitude m B j) e)
  have hterm (j : ℕ) (hj : j ∈ Finset.range (J+1)) :
      ‖E j‖ ≤ F (J-j)*U j*Λ^(-((J+1 : ℕ) : ℝ))*C*D^(2*(J+1)+(m+2)+1) := by
    have hjJ : j ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hN : J-j+1 = J+1-j := by omega
    have hder := hUb j B hB C D hC hD (fun l hl w => hb l (by omega) w)
    have hCj : 0 ≤ U j*C*D^(2*j) :=
      mul_nonneg (mul_nonneg (hU j) hC) (pow_nonneg (zero_le_one.trans hD) _)
    have hinput : ∀ l ≤ 2*(J-j+1)+(m+2)+1, ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ l (localInverseAmplitude m B j) w‖ ≤ (U j*C*D^(2*j))*D^l := by
      intro l hl w
      apply (hder l hl w).trans_eq
      rw [pow_add]
      ring
    have hf := hFb (J-j) e (localInverseAmplitude m B j)
      (localInverseAmplitude_contDiff m hB j) (U j*C*D^(2*j)) D hCj hD hinput Λ hΛ
    have hz : directStationarySum m (J-j+1) Λ
        (antipodalConjugate (localInverseAmplitude m B j)) e = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [localInverseAmplitude_antipodal_coefficient_zero m j k B e he,mul_zero]
    rw [hz,mul_zero,star_zero,add_zero,hN] at hf
    have hw : ‖((Λ^(-(j : ℝ)) : ℝ) : ℂ)‖ = Λ^(-(j : ℝ)) := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hΛp _)]
    dsimp only [E]
    rw [norm_mul,hw]
    apply (mul_le_mul_of_nonneg_left hf (Real.rpow_pos_of_pos hΛp _).le).trans_eq
    calc
      _ = F (J-j)*U j*C*(Λ^(-(j : ℝ))*Λ^(-((J+1-j : ℕ) : ℝ)))*
          D^(2*j+(2*(J+1-j)+(m+2)+1)) := by rw [pow_add]; ring
      _ = _ := by
        rw [stationary_weight_mul hΛp (by omega : j ≤ J+1),
          show 2*j+(2*(J+1-j)+(m+2)+1) = 2*(J+1)+(m+2)+1 by omega]
        ring
  have hsum : p*inverseSphereSum m J Λ B e-z*B e = ∑ j ∈ Finset.range (J+1), E j := by
    rw [← inverse_direct_sum m J Λ B e he]
    simp only [inverseSphereSum,Finset.mul_sum,← Finset.sum_sub_distrib,E]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change ‖p*inverseSphereSum m J Λ B e-z*B e‖ ≤ _
  rw [hsum]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum hterm).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory NormedSpace
open scoped ContDiff
theorem sphereOscillation_displacement {d : ℕ} (r : ℝ) (z : Space d) (hz : z ≠ 0)
    (B : Sphere d → ℂ) :
    sphereOscillation (r*‖z‖) (displacementDirection z hz) B =
      ∫ w : Sphere d, Complex.exp (Complex.I*(r : ℂ)*(inner ℝ (w : Space d) z : ℂ))*B w
        ∂sphereMeasure d := by
  unfold sphereOscillation
  apply integral_congr_ae
  filter_upwards with w
  congr 2
  have hi : (r*‖z‖)*inner ℝ (w : Space d) (normalize z) = r*inner ℝ (w : Space d) z := by
    rw [mul_assoc,← real_inner_smul_right,norm_smul_normalize]
  have hc := congrArg (fun a : ℝ => (a : ℂ)) hi
  push_cast at hc
  push_cast
  change Complex.I*((r : ℂ)*(‖z‖ : ℂ))*(inner ℝ (w : Space d) (normalize z) : ℂ) = _
  calc
    _ = Complex.I*(((r : ℂ)*(‖z‖ : ℂ))*(inner ℝ (w : Space d) (normalize z) : ℂ)) := by ring
    _ = Complex.I*((r : ℂ)*(inner ℝ (w : Space d) z : ℂ)) := congrArg (fun a => Complex.I*a) hc
    _ = _ := by ring
theorem inverseSphereSum_displacement (m J : ℕ) (r : ℝ) (z : Space (m+3)) (hz : z ≠ 0)
    (B : Space (m+3) → ℂ) :
    inverseSphereSum m J (r*‖z‖) B (displacementDirection z hz) =
      inverseDisplacementSum m J r z B := by
  apply Finset.sum_congr rfl
  intro j _
  rw [sphereOscillation_displacement]
theorem displacement_inverse_expansion
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m J : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (z : Space (m+3)), z ≠ 0 →
      ‖normalize z-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8 →
      ∀ B : Space (m+3) → ℂ, ContDiff ℝ ∞ B →
      ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ j ≤ 2*(J+1)+(m+2)+1, ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ r : ℝ, 1 ≤ r*‖z‖ →
      ‖(((r*‖z‖)^(((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ)*inverseDisplacementSum m J r z B -
        Complex.exp (Complex.I*((r*‖z‖ : ℝ) : ℂ))*B (normalize z)‖ ≤
        A*(r*‖z‖)^(-((J+1 : ℕ) : ℝ))*C*D^(2*(J+1)+(m+2)+1) := by
  obtain ⟨A,hA,hAb⟩ := sphere_inverse_expansion hgnomonic hquadratic m J
  refine ⟨A,hA,?_⟩
  intro z hz he B hB C D hC hD hb r hr
  have hh := hAb (displacementDirection z hz) he B hB C D hC hD hb (r*‖z‖) hr
  rw [inverseSphereSum_displacement] at hh
  exact hh
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff Topology
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorJetSymbol
variable {n K L : ℕ} {F : Finset PolicyDescriptor} {Dq : ℝ}
 theorem ambient_eventually_zero (f : DescriptorJetSymbol n K L F Dq)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (x : Space (n+2)) (w : Sphere (n+2))
    {b : PolicyDescriptor} (hb : b ∈ F)
    (hbad : (x,w) ∉ descriptorEndpointGood Q ρ m N σ J (i+1) b) :
    f.ambient Q ρ m N σ J i S A x =ᶠ[𝓝 (w:Space (n+2))] 0 := by
  have hnot : (w:Space (n+2)) ∉ tsupport (descriptorAmbientMask Q ρ m N σ J i b (S b) x) :=
    fun h => hbad (descriptorAmbientMask_tsupport_good Q ρ m N σ J i b (S b) x w h)
  have hz := (notMem_tsupport_iff_eventuallyEq.mp hnot).iteratedFDeriv (𝕜 := ℝ) (f.jet b).order
  filter_upwards [hz] with z hz
  have hj : normalizedAmbientDescriptorJet Q ρ m N σ J i b (S b)
      (f.jet b).order (f.jet b).vectors x z = 0 := by
    simp only [normalizedAmbientDescriptorJet,hz,iteratedFDeriv_zero,Pi.zero_apply,zero_apply,mul_zero]
  have hp : (∏ c ∈ F, normalizedAmbientDescriptorJet Q ρ m N σ J i c (S c)
      (f.jet c).order (f.jet c).vectors x z) = 0 := Finset.prod_eq_zero hb hj
  simp only [ambient,hp,Complex.ofReal_zero,zero_mul,mul_zero,Pi.zero_apply]
 theorem pairAmbient_smooth (f : DescriptorJetSymbol n K L F Dq)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (x y : Space (n+2)) :
    ContDiff ℝ ∞ (f.pairAmbient Q ρ m N σ J i S A x y) :=
  (f.ambient_smooth Q ρ m N σ J i S A x).mul
    (Complex.conjCLE.contDiff.comp (f.ambient_smooth Q ρ m N σ J i S A y))
 theorem pairAmbient_sphere (f : DescriptorJetSymbol n K L F Dq)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (x y : Space (n+2)) (w : Sphere (n+2)) :
    f.pairAmbient Q ρ m N σ J i S A x y w =
      f.value Q ρ m N σ J i S A x w*star (f.value Q ρ m N σ J i S A y w) := by
  simp only [pairAmbient,ambient_sphere]
 theorem pair_stationary_support {m₀ : ℕ}
    (f : DescriptorJetSymbol (m₀+1) K L F Dq)
    (Q : DyadicCube (m₀+3)) (ρ : Measure (Space (m₀+3))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m₀+3)))
    (A : ℝ) (x y : Space (m₀+3)) (w : Sphere (m₀+3)) (j : ℕ)
    (hne : actualStationaryCoefficient m₀ j (f.pairAmbient Q ρ m N σ J i S A x y) w ≠ 0) :
    ∀ b ∈ F, (x,w) ∈ descriptorEndpointGood Q ρ m N σ J (i+1) b ∧
      (y,w) ∈ descriptorEndpointGood Q ρ m N σ J (i+1) b := by
  intro b hb
  constructor
  · by_contra hbad
    have hz := f.ambient_eventually_zero Q ρ m N σ J i S A x w hb hbad
    have he : f.pairAmbient Q ρ m N σ J i S A x y =ᶠ[𝓝 (w:Space (m₀+3))] 0 := by
      filter_upwards [hz] with z hz
      simp only [pairAmbient,hz,Pi.zero_apply,zero_mul]
    have hlocal := actualStationaryCoefficient_local m₀ j w he
    exact hne (hlocal.trans (actualStationaryCoefficient_zero_amplitude m₀ j w))
  · by_contra hbad
    have hz := f.ambient_eventually_zero Q ρ m N σ J i S A y w hb hbad
    have he : f.pairAmbient Q ρ m N σ J i S A x y =ᶠ[𝓝 (w:Space (m₀+3))] 0 := by
      filter_upwards [hz] with z hz
      simp only [pairAmbient,hz,Pi.zero_apply,star_zero,mul_zero]
    have hlocal := actualStationaryCoefficient_local m₀ j w he
    exact hne (hlocal.trans (actualStationaryCoefficient_zero_amplitude m₀ j w))
end DescriptorJetSymbol
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
open scoped Topology
 theorem perpendicularPart_neg_direction {d : ℕ} (w v : Space d) :
    perpendicularPart (-w) v = perpendicularPart w v := by
  simp [perpendicularPart,inner_neg_left]
 theorem finiteTubeCount_opposite {d : ℕ} {ι : Type} (S : Finset ι)
    (v : ι → Space d) (W : ℝ) (w : Sphere d) :
    finiteTubeCount S v W (oppositePole w) = finiteTubeCount S v W w := by
  classical
  unfold finiteTubeCount
  congr 1
  apply Finset.filter_congr
  intro a _
  simp only [angularTubeEvent,Set.mem_ofPred_eq,oppositePole_coe,
    perpendicularPart_neg_direction]
 theorem projectionCollision_neg_direction {d : ℕ} (μ : Measure (Space d))
    (w : Space d) (W : ℝ) : projectionCollision μ (-w) W = projectionCollision μ w W := by
  simp only [projectionCollision,inner_neg_right,abs_neg]
 theorem descriptorGoodDirections_opposite {d : ℕ}
    (Q : DyadicCube d) (ρ : Measure (Space d)) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (P : List (Fin d → Bool)) (b : PolicyDescriptor)
    (w : Sphere d) :
    oppositePole w ∈ descriptorGoodDirections Q ρ m N σ J i P b ↔
      w ∈ descriptorGoodDirections Q ρ m N σ J i P b := by
  classical
  cases b with
  | parallel g p =>
    simp only [descriptorGoodDirections,Regularization.parallelGoodSet]
    split_ifs <;> simp only [mem_ofPred_eq,Regularization.parallelTestCount,
      finiteTubeCount_opposite,mem_empty_iff_false]
  | projection p t =>
    simp only [descriptorGoodDirections,Regularization.conditionalProjectionGoodSet]
    split_ifs <;> simp only [projectionGoodSet,mem_ofPred_eq,oppositePole_coe,
      projectionCollision_neg_direction,mem_empty_iff_false]
 theorem descriptorEndpointGood_opposite {d : ℕ}
    (Q : DyadicCube d) (ρ : Measure (Space d)) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor) (x : Space d) (w : Sphere d) :
    (x,oppositePole w) ∈ descriptorEndpointGood Q ρ m N σ J i b ↔
      (x,w) ∈ descriptorEndpointGood Q ρ m N σ J i b := by
  simp only [descriptorEndpointGood,mem_ofPred_eq,descriptorGoodDirections_opposite]
 theorem DescriptorJetSymbol.pair_incoming_stationary_support {m₀ K L : ℕ}
    {F : Finset PolicyDescriptor} {Dq : ℝ} (f : DescriptorJetSymbol (m₀+1) K L F Dq)
    (Q : DyadicCube (m₀+3)) (ρ : Measure (Space (m₀+3))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m₀+3)))
    (A : ℝ) (x y : Space (m₀+3)) (w : Sphere (m₀+3)) (j : ℕ)
    (hne : actualStationaryCoefficient m₀ j
      (antipodalConjugate (f.pairAmbient Q ρ m N σ J i S A x y)) w ≠ 0) :
    ∀ b ∈ F, (x,w) ∈ descriptorEndpointGood Q ρ m N σ J (i+1) b ∧
      (y,w) ∈ descriptorEndpointGood Q ρ m N σ J (i+1) b := by
  have hneg : Filter.Tendsto (fun z : Space (m₀+3) => -z)
      (𝓝 (w:Space (m₀+3))) (𝓝 (oppositePole w:Space (m₀+3))) :=
    continuous_neg.continuousAt
  intro b hb
  constructor
  · by_contra hbad
    have hbad' : (x,oppositePole w) ∉ descriptorEndpointGood Q ρ m N σ J (i+1) b :=
      fun h => hbad ((descriptorEndpointGood_opposite Q ρ m N σ J (i+1) b x w).mp h)
    have hz := (f.ambient_eventually_zero Q ρ m N σ J i S A x (oppositePole w) hb hbad').comp_tendsto hneg
    have he : antipodalConjugate (f.pairAmbient Q ρ m N σ J i S A x y) =ᶠ[𝓝 (w:Space (m₀+3))] 0 := by
      filter_upwards [hz] with z hz
      change f.ambient Q ρ m N σ J i S A x (-z) = 0 at hz
      simp only [antipodalConjugate,DescriptorJetSymbol.pairAmbient,hz,Pi.zero_apply,zero_mul,star_zero]
    exact hne ((actualStationaryCoefficient_local m₀ j w he).trans
      (actualStationaryCoefficient_zero_amplitude m₀ j w))
  · by_contra hbad
    have hbad' : (y,oppositePole w) ∉ descriptorEndpointGood Q ρ m N σ J (i+1) b :=
      fun h => hbad ((descriptorEndpointGood_opposite Q ρ m N σ J (i+1) b y w).mp h)
    have hz := (f.ambient_eventually_zero Q ρ m N σ J i S A y (oppositePole w) hb hbad').comp_tendsto hneg
    have he : antipodalConjugate (f.pairAmbient Q ρ m N σ J i S A x y) =ᶠ[𝓝 (w:Space (m₀+3))] 0 := by
      filter_upwards [hz] with z hz
      change f.ambient Q ρ m N σ J i S A y (-z) = 0 at hz
      simp only [antipodalConjugate,DescriptorJetSymbol.pairAmbient,hz,Pi.zero_apply,star_zero,mul_zero]
    exact hne ((actualStationaryCoefficient_local m₀ j w he).trans
      (actualStationaryCoefficient_zero_amplitude m₀ j w))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open PlanarFalconer (PolicyDescriptor)
 theorem mem_validDescriptors (N : ℕ) (b : PolicyDescriptor) :
    b ∈ validDescriptors N ↔ descriptorValid N b := by
  constructor
  · exact fun hb => (Finset.mem_filter.mp hb).2
  · intro hb
    apply Finset.mem_filter.mpr
    refine ⟨?_,hb⟩
    cases b with
    | parallel g p =>
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      exact ⟨(g,p),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by
        change g ≤ p ∧ p ≤ N at hb; omega),Finset.mem_range.mpr (by
        change g ≤ p ∧ p ≤ N at hb; omega)⟩,rfl⟩
    | projection p t =>
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      exact ⟨(p,t),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by
        change p ≤ t ∧ t ≤ N at hb; omega),Finset.mem_range.mpr (by
        change p ≤ t ∧ t ≤ N at hb; omega)⟩,rfl⟩
 theorem validDescriptors_card (N : ℕ) : (validDescriptors N).card ≤ 2*(N+1)^2 := by
  apply (Finset.card_filter_le _ _).trans
  apply (Finset.card_union_le _ _).trans
  have hp := Finset.card_image_le (s := Finset.range (N+1) ×ˢ Finset.range (N+1))
    (f := fun p => PolicyDescriptor.parallel p.1 p.2)
  have ht := Finset.card_image_le (s := Finset.range (N+1) ×ˢ Finset.range (N+1))
    (f := fun p => PolicyDescriptor.projection p.1 p.2)
  simpa only [Finset.card_product,Finset.card_range,pow_two,two_mul] using Nat.add_le_add hp ht
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open PlanarFalconer (PolicyDescriptor)
variable {d : ℕ}
 theorem descriptorTestBad_measurable (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J : ℕ) (b : PolicyDescriptor)
    {G : Set (Space d × Space d)} (hG : MeasurableSet G) :
    MeasurableSet (descriptorTestBad w₀ Q ρ profile N σ J b G) :=
  hG.inter (((descriptorEndpointGood_measurable Q ρ profile N σ J 0 b).preimage
    (measurable_fst.prodMk ((normalizeToSphere_measurable w₀).comp
      (measurable_snd.sub measurable_fst)))).compl)
namespace Regularization
 theorem uniform_source_test_bad_mass {σ : ℝ} (hσ : 0 < σ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube d), Q.side = 1 →
      ∀ (μ : Measure (Space d)) [IsProbabilityMeasure μ], ∀ B : ℕ,
      0 < B → (B:ℝ) ≤ σ*(N:ℝ) → (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^σ →
      ∀ p₀ ∈ regularizationLeaves Q μ N, ∀ b : PolicyDescriptor, descriptorValid N b →
      ∀ (ν : Measure (Space d)) [IsProbabilityMeasure ν], ∀ w₀ : Sphere d,
      ∀ G : Set (Space d × Space d), MeasurableSet G →
      (∀ᵐ x ∂sourceClass Q μ N B p₀, ∀ u : Space d, ∀ r : ℝ,
        ((2:ℝ)^N)^(-1:ℝ) ≤ r → r ≤ 1 →
        originalRadialSphereLaw w₀ ν G x {w : Sphere d | dist (w:Space d) u < r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^σ*r^((d:ℝ)/2))) →
      ∀ J : ℕ,
      ((sourceClass Q μ N B p₀).prod ν)
        (descriptorTestBad w₀ Q (sourceClass Q μ N B p₀)
          (fun u => sourceUnitProfile Q μ N B p₀ (u/N)) N σ J b G) ≤
        ENNReal.ofReal (((2:ℝ)^N)^(-σ)) := by
  obtain ⟨N₀,h₀⟩ := uniform_descriptor_exceptional (d := d) hσ
  refine ⟨N₀,?_⟩
  intro N hN Q hQ μ _ B hB hwidth hlarge p₀ hp₀ b hb ν _ w₀ G hG hcap J
  let ρ := sourceClass Q μ N B p₀
  let profile := fun u => sourceUnitProfile Q μ N B p₀ (u/N)
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  let : IsProbabilityMeasure ρ := regularization_class_probability Q hside μ N B hp₀
  have hcarry : ∀ᵐ x ∂ρ, x ∈ Q.carrier := ae_iff.mpr (sourceClass_parent Q hside μ N B p₀)
  have hmass : ∀ᵐ x ∂ρ,
      ν {y | (x,y) ∈ descriptorTestBad w₀ Q ρ profile N σ J b G} ≤
        ENNReal.ofReal (((2:ℝ)^N)^(-σ)) := by
    filter_upwards [hcap,hcarry,ae_occupied_anchors Q ρ] with x hcx hx hocc
    obtain ⟨P,hP,hxp⟩ := Q.mem_descendant_at_depth (PlanarFalconer.descriptorAnchor b) hx
    have hlen := (mem_cubePaths _ _ _).mp hP
    let V := originalRadialSphereLaw w₀ ν G x
    have hv : V univ ≤ 1 := (originalRadialSphereLaw_mass_le w₀ ν G x).trans (by simp)
    have hh := h₀ N hN Q hQ μ B hB hwidth hlarge p₀ hp₀ b hb P hlen
      (hocc P hxp) V hv hcx J
    rw [originalRadialSphereLaw_apply w₀ ν G x _
      (descriptorGoodDirections_measurable Q ρ profile N σ J 0 P b).compl] at hh
    convert hh using 1
    congr 1
    ext y
    simp only [descriptorTestBad,mem_inter_iff,mem_ofPred_eq,mem_compl_iff,
      descriptorEndpointGood_on_cell Q ρ profile N σ J 0 b P hlen hxp]
  rw [Measure.prod_apply (descriptorTestBad_measurable w₀ Q ρ profile N σ J b hG)]
  exact (lintegral_mono_ae hmass).trans_eq (by rw [lintegral_const,measure_univ,mul_one])
end Regularization
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open PlanarFalconer (PolicyDescriptor)
variable {d : ℕ}
 theorem allDescriptorTestBad_measurable (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J : ℕ) {G : Set (Space d × Space d)} (hG : MeasurableSet G) :
    MeasurableSet (allDescriptorTestBad w₀ Q ρ profile N σ J G) :=
  Finset.measurableSet_biUnion _ (fun b _ =>
    descriptorTestBad_measurable w₀ Q ρ profile N σ J b hG)
 theorem allDescriptorTestBad_mass (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ ν : Measure (Space d)) (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J : ℕ)
    (G : Set (Space d × Space d)) {ε : ℝ≥0∞}
    (hbad : ∀ b, descriptorValid N b →
      (ρ.prod ν) (descriptorTestBad w₀ Q ρ profile N σ J b G) ≤ ε) :
    (ρ.prod ν) (allDescriptorTestBad w₀ Q ρ profile N σ J G) ≤
      (2*(N+1)^2:ℕ)*ε := by
  apply (measure_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _b ∈ validDescriptors N, ε := Finset.sum_le_sum
      (fun b hb => hbad b ((mem_validDescriptors N b).mp hb))
    _ = ((validDescriptors N).card:ℝ≥0∞)*ε := by simp
    _ ≤ _ := mul_le_mul' (by exact_mod_cast validDescriptors_card N) le_rfl
 theorem normalizeToSphere_neg (w₀ : Sphere d) {v : Space d} (hv : v ≠ 0) :
    normalizeToSphere w₀ (-v) = oppositePole (normalizeToSphere w₀ v) := by
  apply Subtype.ext
  simp only [normalizeToSphere_coe_of_ne w₀ (neg_ne_zero.mpr hv),oppositePole_coe,
    normalizeToSphere_coe_of_ne w₀ hv,NormedSpace.normalize_neg]
 theorem uniform_all_tests_restoration {σ : ℝ} (hσ : 0 < σ) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube d), Q.side = 1 →
      ∀ (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (profile : ℝ → ℝ)
        (F : Finset PolicyDescriptor), F ⊆ validDescriptors N →
      ∀ S : PolicyDescriptor → Finset (Sphere d),
        (∀ b ∈ F, ∀ w : Sphere d, ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2) →
      ∀ (w₀ : Sphere d) (G : Set (Space d × Space d)) (x y : Space d),
      x ∈ Q.carrier → x ≠ y → (x,y) ∈ G →
      (x,y) ∉ allDescriptorTestBad w₀ Q ρ profile N σ J G →
      descriptorAmbientProduct Q ρ profile N σ J 0 F S x (NormedSpace.normalize (x-y)) = 1 := by
  obtain ⟨N₀,h₀⟩ := uniform_descriptorProduct_core (d := d) hσ hJ
  refine ⟨N₀,?_⟩
  intro N hN Q hQ ρ _ profile F hF S hS w₀ G x y hx hxy hG hgood
  have hne : y-x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hneg : normalizeToSphere w₀ (x-y) = oppositePole (normalizeToSphere w₀ (y-x)) := by
    simpa only [neg_sub] using normalizeToSphere_neg w₀ hne
  have hcore := h₀ N hN Q hQ ρ profile F
    (fun b hb => (mem_validDescriptors N b).mp (hF hb)) S hS 0 x hx
    (normalizeToSphere w₀ (x-y)) (by
      intro b hb
      rw [hneg,descriptorEndpointGood_opposite]
      by_contra hn
      apply hgood
      exact mem_iUnion₂.mpr ⟨b,hF hb,hG,hn⟩)
  rw [← descriptorAmbientProduct_sphere] at hcore
  simpa only [normalizeToSphere_coe_of_ne w₀ (sub_ne_zero.mpr hxy)] using hcore
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem HasBorelProductPartition.mono_bound {d : ℕ} {S : Set (Space d × Space d)}
    {K L : ℝ} (h : HasBorelProductPartition S K) (hKL : K ≤ L) :
    HasBorelProductPartition S L := by
  obtain ⟨n,hn,A,B,hAB,hdis,hS⟩ := h
  exact ⟨n,hn.trans hKL,A,B,hAB,hdis,hS⟩
theorem borel_product_partition_of_finset {d : ℕ} {ι : Type}
    (T : Finset ι) (A B : ι → Set (Space d))
    (hm : ∀ i ∈ T, MeasurableSet (A i) ∧ MeasurableSet (B i))
    (hd : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (A i ×ˢ B i) (A j ×ˢ B j)) :
    HasBorelProductPartition (⋃ i ∈ T, A i ×ˢ B i) (T.card:ℝ) := by
  classical
  let e := T.equivFin
  refine ⟨T.card,le_rfl,(fun i => A (e.symm i).val),(fun i => B (e.symm i).val),?_,?_,?_⟩
  · intro i
    exact hm _ (e.symm i).property
  · intro i j hij
    apply hd _ (e.symm i).property _ (e.symm j).property
    intro h
    apply hij
    exact e.symm.injective (Subtype.ext h)
  · ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i,hi,hz⟩
      refine ⟨e ⟨i,hi⟩,?_⟩
      simpa only [Equiv.symm_apply_apply] using hz
    · rintro ⟨i,hz⟩
      exact ⟨(e.symm i).val,(e.symm i).property,hz⟩
theorem borel_product_partition_single {d : ℕ} {A B : Set (Space d)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    HasBorelProductPartition (A ×ˢ B) 1 := by
  refine ⟨1,by norm_num,(fun _ => A),(fun _ => B),(fun _ => ⟨hA,hB⟩),?_,?_⟩
  · intro i j hij
    exact (hij (Subsingleton.elim _ _)).elim
  · ext z
    simp only [mem_iUnion]
    exact ⟨fun hz => ⟨0,hz⟩,fun ⟨_,hz⟩ => hz⟩
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped BigOperators
variable {d : ℕ}
theorem finite_product_restriction {ι : Type} [Fintype ι]
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A B : ι → Set (Space d))
    (hm : ∀ i, MeasurableSet (A i) ∧ MeasurableSet (B i))
    (hd : Pairwise fun i j => Disjoint (A i ×ˢ B i) (A j ×ˢ B j)) :
    (μ.prod ν).restrict (⋃ i, A i ×ˢ B i) =
      ∑ i, (μ.restrict (A i)).prod (ν.restrict (B i)) := by
  rw [Measure.restrict_iUnion hd (fun i => (hm i).1.prod (hm i).2),
    Measure.sum_fintype]
  simp only [Measure.prod_restrict]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
 theorem classMeasure_eq_mass_smul (Q : DyadicCube d) (μ : Measure (Space d))
    [IsFiniteMeasure μ] (L : Finset (CellPath d)) (f : CellPath d → List ℕ) (T : List ℕ)
    (hT : classMeasure Q μ L f T univ ≠ 0) :
    classMeasure Q μ L f T =
      classMeasure Q μ L f T univ • normalizedClass Q μ L f T := by
  let : IsFiniteMeasure (classMeasure Q μ L f T) := by unfold classMeasure; infer_instance
  rw [normalizedClass,smul_smul,ENNReal.mul_inv_cancel hT (measure_ne_top _ _),one_smul]
 theorem retained_class_mass_sum_le_one (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    {N : ℕ} {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N)
    (f : CellPath d → List ℕ) (F : Finset (List ℕ)) (hF : F ⊆ L.image f) :
    (∑ T ∈ F, classMeasure Q μ L f T univ) ≤ 1 := by
  apply (Finset.sum_le_sum_of_subset hF).trans
  rw [class_mass_sum Q hQ μ hL f]
  exact prob_le_one
 theorem class_original_pair_bad_mass (Q : DyadicCube d) (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [SFinite ν] (L : Finset (CellPath d)) (f : CellPath d → List ℕ)
    (T : List ℕ) (hT : classMeasure Q μ L f T univ ≠ 0)
    (B : Set (Space d × Space d)) (hB : MeasurableSet B) {ε : ℝ≥0∞}
    (hsmall : ((normalizedClass Q μ L f T).prod ν) B ≤ ε) :
    (μ.prod ν) ((leafUnion Q (classLeaves L f T) ×ˢ univ) ∩ B) ≤
      classMeasure Q μ L f T univ*ε := by
  have he : (μ.prod ν) ((leafUnion Q (classLeaves L f T) ×ˢ univ) ∩ B) =
      ((classMeasure Q μ L f T).prod ν) B := by
    change _ = ((μ.restrict (leafUnion Q (classLeaves L f T))).prod ν) B
    conv_rhs => rw [← Measure.restrict_univ (μ := ν)]
    rw [Measure.prod_restrict,Measure.restrict_apply hB,inter_comm]
  have hp : (classMeasure Q μ L f T).prod ν =
      classMeasure Q μ L f T univ • ((normalizedClass Q μ L f T).prod ν) := by
    conv_lhs => rw [classMeasure_eq_mass_smul Q μ L f T hT]
    rw [Measure.prod_smul_left]
  rw [he,hp,Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul' le_rfl hsmall
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
 theorem retained_classes_bad_mass (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [SFinite ν]
    {N : ℕ} {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N)
    (f : CellPath d → List ℕ) (F : Finset (List ℕ)) (hF : F ⊆ L.image f)
    (hpos : ∀ T ∈ F, classMeasure Q μ L f T univ ≠ 0)
    (B : List ℕ → Set (Space d × Space d)) (hB : ∀ T ∈ F, MeasurableSet (B T))
    {ε : ℝ≥0∞} (hsmall : ∀ T ∈ F, ((normalizedClass Q μ L f T).prod ν) (B T) ≤ ε) :
    (μ.prod ν) (⋃ T ∈ F, (leafUnion Q (classLeaves L f T) ×ˢ univ) ∩ B T) ≤ ε := by
  apply (measure_biUnion_finset_le F _).trans
  calc
    _ ≤ ∑ T ∈ F, classMeasure Q μ L f T univ*ε := Finset.sum_le_sum
      (fun T hT => class_original_pair_bad_mass Q μ ν L f T (hpos T hT) (B T) (hB T hT) (hsmall T hT))
    _ = (∑ T ∈ F, classMeasure Q μ L f T univ)*ε := (Finset.sum_mul ..).symm
    _ ≤ 1*ε := mul_le_mul' (retained_class_mass_sum_le_one Q hQ μ hL f F hF) le_rfl
    _ = ε := one_mul ε
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem sourceClass_eq_normalized (Q : DyadicCube d) (μ : Measure (Space d))
    (N B : ℕ) (p : CellPath d) (T : List ℕ) (hp : regularizationLabel Q μ N B p = T) :
    sourceClass Q μ N B p =
      normalizedClass Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) T := by
  unfold sourceClass
  rw [hp]
theorem regularizationTestBad_measurable (w₀ : Sphere d) (Q : DyadicCube d)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (N B : ℕ) (t : ℝ≥0∞) (σ : ℝ) (J : ℕ) (p : List ℕ → CellPath d)
    (hp : ∀ T ∈ regularizationIndex Q μ N B t, p T ∈ regularizationLeaves Q μ N)
    (hQ : 0 < Q.side) {G : Set (Space d × Space d)} (hG : MeasurableSet G) :
    MeasurableSet (regularizationTestBad w₀ Q μ N B t σ J p G) := by
  apply Finset.measurableSet_biUnion
  intro T hT
  let : IsProbabilityMeasure (sourceClass Q μ N B (p T)) :=
    regularization_class_probability Q hQ μ N B (hp T hT)
  exact ((regularizationSet_measurable Q μ N B T).prod MeasurableSet.univ).inter
    (allDescriptorTestBad_measurable w₀ Q _ _ N σ J hG)
theorem uniform_regularization_test_bad_mass {σ : ℝ} (hσ : 0 < σ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube d), Q.side = 1 →
      ∀ (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ∀ B : ℕ, 0 < B → (B:ℝ) ≤ σ*(N:ℝ) →
        (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^σ →
      ∀ t : ℝ≥0∞, 0 < t → ∀ p : List ℕ → CellPath d,
      (∀ T ∈ regularizationIndex Q μ N B t, p T ∈ regularizationLeaves Q μ N) →
      (∀ T ∈ regularizationIndex Q μ N B t, regularizationLabel Q μ N B (p T) = T) →
      ∀ (w₀ : Sphere d) (G : Set (Space d × Space d)), MeasurableSet G →
      (∀ᵐ x ∂μ, ∀ u : Space d, ∀ r : ℝ,
        ((2:ℝ)^N)^(-1:ℝ) ≤ r → r ≤ 1 →
        originalRadialSphereLaw w₀ ν G x {w : Sphere d | dist (w:Space d) u < r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^σ*r^((d:ℝ)/2))) →
      ∀ J : ℕ, (μ.prod ν) (regularizationTestBad w₀ Q μ N B t σ J p G) ≤
        (2*(N+1)^2:ℕ)*ENNReal.ofReal (((2:ℝ)^N)^(-σ)) := by
  obtain ⟨N₀,h₀⟩ := uniform_source_test_bad_mass (d := d) hσ
  refine ⟨N₀,?_⟩
  intro N hN Q hQ μ ν _ _ B hB hwidth hlarge t ht p hp hlabel w₀ G hG hcap J
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  apply retained_classes_bad_mass Q hside μ ν
    (fun P hP => (Finset.mem_filter.mp hP).1)
    (regularizationLabel Q μ N B) (regularizationIndex Q μ N B t)
    (fun T hT => (Finset.mem_filter.mp hT).1)
  · intro T hT
    exact (ht.trans_le (Finset.mem_filter.mp hT).2).ne'
  · intro T hT
    let : IsProbabilityMeasure (sourceClass Q μ N B (p T)) :=
      regularization_class_probability Q hside μ N B (hp T hT)
    exact allDescriptorTestBad_measurable w₀ Q _ _ N σ J hG
  · intro T hT
    change ((normalizedClass Q μ (regularizationLeaves Q μ N)
      (regularizationLabel Q μ N B) T).prod ν)
      (allDescriptorTestBad w₀ Q (sourceClass Q μ N B (p T))
        (fun u => sourceUnitProfile Q μ N B (p T) (u/N)) N σ J G) ≤ _
    rw [← sourceClass_eq_normalized Q μ N B (p T) T (hlabel T hT)]
    apply allDescriptorTestBad_mass
    intro b hb
    exact h₀ N hN Q hQ μ B hB hwidth hlarge (p T) (hp T hT) b hb ν w₀ G hG
      ((sourceClass_absolutelyContinuous Q μ N B (p T)).ae_le hcap) J
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem four_pair_lintegral_regroup (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (F : (Space d × Space d) × (Space d × Space d) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂(μ.prod ν).prod (μ.prod ν)) =
      ∫⁻ xx, ∫⁻ yy, F ((xx.1,yy.1),(xx.2,yy.2)) ∂ν.prod ν ∂μ.prod μ := by
  calc
    _ = ∫⁻ x, ∫⁻ y, ∫⁻ x', ∫⁻ y', F ((x,y),(x',y')) ∂ν ∂μ ∂ν ∂μ := by
      rw [lintegral_prod _ hF.aemeasurable,
        lintegral_prod _ hF.lintegral_prod_right'.aemeasurable]
      apply lintegral_congr
      intro x
      apply lintegral_congr
      intro y
      exact lintegral_prod _ ((hF.comp (by fun_prop)).aemeasurable)
    _ = ∫⁻ x, ∫⁻ x', ∫⁻ y, ∫⁻ y', F ((x,y),(x',y')) ∂ν ∂ν ∂μ ∂μ := by
      apply lintegral_congr
      intro x
      apply lintegral_lintegral_swap
      have hm : Measurable (fun z : (Space d × Space d) × Space d => F ((x,z.1.1),(z.1.2,z.2))) :=
        hF.comp (by fun_prop)
      exact hm.lintegral_prod_right'.aemeasurable
    _ = _ := by
      have hm : Measurable (fun z : (Space d × Space d) × (Space d × Space d) =>
          F ((z.1.1,z.2.1),(z.1.2,z.2.2))) := hF.comp (by fun_prop)
      rw [lintegral_prod _ hm.lintegral_prod_right'.aemeasurable]
      apply lintegral_congr
      intro x
      apply lintegral_congr
      intro x'
      exact (lintegral_prod (fun yy : Space d × Space d => F ((x,yy.1),(x',yy.2)))
        ((hF.comp (by fun_prop)).aemeasurable)).symm
theorem pair_collision_fiber_bound (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (S : Set ((Space d × Space d) × (Space d × Space d))) (hS : MeasurableSet S)
    (K : ℝ≥0∞)
    (hbound : ∀ᵐ xx ∂μ.prod μ,
      (ν.prod ν) {yy | ((xx.1,yy.1),(xx.2,yy.2)) ∈ S} ≤ K) :
    ((μ.prod ν).prod (μ.prod ν)) S ≤ (μ univ)^2*K := by
  have hm : Measurable (S.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hS
  have he := four_pair_lintegral_regroup μ ν _ hm
  rw [lintegral_indicator hS,lintegral_const] at he
  simp only [one_mul,Measure.restrict_apply_univ] at he
  have hinner (xx : Space d × Space d) :
      (∫⁻ yy, S.indicator (fun _ => (1:ℝ≥0∞)) ((xx.1,yy.1),(xx.2,yy.2)) ∂ν.prod ν) =
      (ν.prod ν) {yy | ((xx.1,yy.1),(xx.2,yy.2)) ∈ S} := by
    change (∫⁻ yy, {yy : Space d × Space d | ((xx.1,yy.1),(xx.2,yy.2)) ∈ S}.indicator
      (fun _ => (1:ℝ≥0∞)) yy ∂ν.prod ν) = _
    have hmeas : MeasurableSet {yy : Space d × Space d | ((xx.1,yy.1),(xx.2,yy.2)) ∈ S} :=
      hS.preimage (show Measurable (fun yy : Space d × Space d => ((xx.1,yy.1),(xx.2,yy.2))) by fun_prop)
    rw [lintegral_indicator hmeas]
    simp
  simp_rw [hinner] at he
  rw [he]
  calc
    _ ≤ ∫⁻ _xx, K ∂μ.prod μ := lintegral_mono_ae hbound
    _ = _ := by
      rw [lintegral_const,← univ_prod_univ,Measure.prod_prod]
      simp only [pow_two,mul_comm]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem norm_linearization_bounds (u v : E) (hu : 0 < ‖u‖) :
    0 ≤ ‖v‖-inner ℝ (‖u‖⁻¹ • u) v ∧
      ‖v‖-inner ℝ (‖u‖⁻¹ • u) v ≤ ‖v-u‖^2/(2*‖u‖) := by
  have hi : inner ℝ (‖u‖⁻¹ • u) v = inner ℝ u v/‖u‖ := by
    rw [real_inner_smul_left]
    ring
  rw [hi]
  have hb : inner ℝ u v/‖u‖ ≤ ‖v‖ := by
    apply (div_le_iff₀ hu).mpr
    exact (real_inner_le_norm u v).trans_eq (mul_comm _ _)
  have he : 2*‖u‖*(‖v‖-inner ℝ u v/‖u‖) =
      ‖v-u‖^2-(‖v‖-‖u‖)^2 := by
    have hs := norm_sub_sq_real v u
    rw [real_inner_comm u v] at hs
    field_simp
    nlinarith
  refine ⟨sub_nonneg.mpr hb,?_⟩
  apply (le_div_iff₀ (mul_pos (by norm_num) hu)).mpr
  nlinarith [sq_nonneg (‖v‖-‖u‖)]
theorem norm_linearization_abs_le (u v : E) (hu : 0 < ‖u‖) :
    |‖v‖-inner ℝ (‖u‖⁻¹ • u) v| ≤ ‖v-u‖^2/(2*‖u‖) := by
  rw [abs_of_nonneg (norm_linearization_bounds u v hu).1]
  exact (norm_linearization_bounds u v hu).2
omit [InnerProductSpace ℝ E] in
theorem pair_displacement_bound (x y c₁ c₂ : E) {δ₁ δ₂ : ℝ}
    (h₁ : ‖x-c₁‖ ≤ δ₁) (h₂ : ‖y-c₂‖ ≤ δ₂) :
    ‖(x-y)-(c₁-c₂)‖ ≤ δ₁+δ₂ := by
  have he : (x-y)-(c₁-c₂) = (x-c₁)-(y-c₂) := by abel
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)
theorem DyadicCube.distance_linearization {d : ℕ} (P Q : DyadicCube d)
    (hP : 0 < P.side) (hQ : Q.side = P.side)
    {g : ℝ} (hg : 0 < g) (hsep : g ≤ ‖P.center-Q.center‖)
    {x y : Space d} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier) :
    |dist x y-inner ℝ (‖P.center-Q.center‖⁻¹ • (P.center-Q.center)) (x-y)| ≤
      2*(d:ℝ)*P.side^2/g := by
  have hQp : 0 < Q.side := by rw [hQ]; exact hP
  have hδ : ‖(x-y)-(P.center-Q.center)‖ ≤ 2*Real.sqrt d*P.side := by
    have h₁ := P.dist_le hP.le hx (P.center_mem hP)
    have h₂ := Q.dist_le hQp.le hy (Q.center_mem hQp)
    rw [hQ] at h₂
    simpa only [dist_eq_norm,two_mul,mul_add,add_mul] using
      pair_displacement_bound x y P.center Q.center h₁ h₂
  have hsquare : ‖(x-y)-(P.center-Q.center)‖^2 ≤ 4*(d:ℝ)*P.side^2 := by
    have hh := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hδ
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)]
  have hnorm : 0 < ‖P.center-Q.center‖ := hg.trans_le hsep
  rw [dist_eq_norm]
  apply (norm_linearization_abs_le _ _ hnorm).trans
  calc
    _ ≤ (4*(d:ℝ)*P.side^2)/(2*‖P.center-Q.center‖) :=
      div_le_div_of_nonneg_right hsquare (by positivity)
    _ ≤ (4*(d:ℝ)*P.side^2)/(2*g) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hsep (by norm_num))
    _ = _ := by ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem projection_shifted_band_bound (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (e : Space d) {w : ℝ} (hw : 0 < w) (C s : ℝ) :
    (μ.prod μ) {z : Space d × Space d | |inner ℝ e (z.1-z.2)-s| ≤ C*w} ≤
      ((PlanarFalconer.bandOffsets C).card : ℝ≥0∞) *
        (μ.prod μ) {z : Space d × Space d | |inner ℝ e (z.1-z.2)| ≤ w} := by
  let f : Space d → ℝ := fun y => inner ℝ e y
  have hf : Measurable f := by dsimp [f]; fun_prop
  let ν := Measure.map f μ
  have he (v s : ℝ) :
      (ν.prod ν) {z : ℝ × ℝ | |z.1-z.2-s| ≤ v} =
      (μ.prod μ) {z : Space d × Space d | |inner ℝ e (z.1-z.2)-s| ≤ v} := by
    rw [show ν.prod ν = Measure.map (Prod.map f f) (μ.prod μ) from
      Measure.map_prod_map μ μ hf hf,Measure.map_apply (hf.prodMap hf) (by measurability)]
    congr 1
    ext z
    change |f z.1-f z.2-s| ≤ v ↔ |inner ℝ e (z.1-z.2)-s| ≤ v
    simp only [f,inner_sub_right]
  have h := PlanarFalconer.real_bin_shifted_self_band_bound ν hw C s
  rw [he] at h
  have hz := he w 0
  simp only [sub_zero] at hz
  rwa [hz] at h
theorem affine_distance_collision {x x' y y' e : Space d} {w : ℝ}
    (hx : |dist x y-inner ℝ e (x-y)| ≤ w)
    (hx' : |dist x' y'-inner ℝ e (x'-y')| ≤ w)
    (hc : |dist x y-dist x' y'| ≤ w) :
    |inner ℝ e (y-y')-inner ℝ e (x-x')| ≤ 3*w := by
  have he : inner ℝ e (y-y')-inner ℝ e (x-x') =
      -(inner ℝ e (x-y)-inner ℝ e (x'-y')) := by
    simp only [inner_sub_right]
    ring
  rw [he,abs_neg]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  obtain ⟨h₃,h₄⟩ := abs_le.mp hx'
  obtain ⟨h₅,h₆⟩ := abs_le.mp hc
  exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem local_distance_collision_bound (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (P Q : DyadicCube d) (e : Space d) {w : ℝ} (hw : 0 < w)
    (haff : ∀ x ∈ P.carrier, ∀ y ∈ Q.carrier, |dist x y-inner ℝ e (x-y)| ≤ w)
    {H : ℝ≥0∞}
    (hproj : ((ν.restrict Q.carrier).prod (ν.restrict Q.carrier))
      {z : Space d × Space d | |inner ℝ e (z.1-z.2)| ≤ w} ≤ H) :
    (((μ.restrict P.carrier).prod (ν.restrict Q.carrier)).prod
      ((μ.restrict P.carrier).prod (ν.restrict Q.carrier)))
        {z | |dist z.1.1 z.1.2-dist z.2.1 z.2.2| ≤ w} ≤
      (μ P.carrier)^2 * (((PlanarFalconer.bandOffsets 3).card : ℝ≥0∞)*H) := by
  apply (pair_collision_fiber_bound (μ.restrict P.carrier) (ν.restrict Q.carrier)
    _ (by measurability) (((PlanarFalconer.bandOffsets 3).card : ℝ≥0∞)*H) ?_).trans_eq
      (by simp)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem P.measurable),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem P.measurable)] with xx hx hx'
  apply le_trans _ (mul_le_mul' le_rfl hproj)
  apply le_trans _ (projection_shifted_band_bound (ν.restrict Q.carrier) e hw 3
    (inner ℝ e (xx.1-xx.2)))
  apply measure_mono_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem Q.measurable),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem Q.measurable)] with yy hy hy'
  intro hc
  exact affine_distance_collision (haff xx.1 hx yy.1 hy) (haff xx.2 hx' yy.2 hy') hc
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem normalized_difference_le (u v : E) (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) :
    ‖‖v‖⁻¹ • v - ‖u‖⁻¹ • u‖ ≤ 2*‖v-u‖/‖u‖ := by
  have he : ‖v‖⁻¹ • v - ‖u‖⁻¹ • u =
      ‖u‖⁻¹ • (v-u) + (‖v‖⁻¹-‖u‖⁻¹) • v := by module
  have hnorm : ‖(‖v‖⁻¹-‖u‖⁻¹) • v‖ = |‖u‖-‖v‖|/‖u‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _ = |(‖v‖⁻¹-‖u‖⁻¹)*‖v‖| := by rw [abs_mul,abs_of_pos hv]
      _ = |(‖u‖-‖v‖)/‖u‖| := by congr 1; field_simp
      _ = _ := by rw [abs_div,abs_of_pos hu]
  rw [he]
  calc
    _ ≤ ‖‖u‖⁻¹ • (v-u)‖ + ‖(‖v‖⁻¹-‖u‖⁻¹) • v‖ := norm_add_le _ _
    _ = ‖v-u‖/‖u‖ + |‖u‖-‖v‖|/‖u‖ := by
      rw [hnorm,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hu]
      ring
    _ ≤ ‖v-u‖/‖u‖ + ‖v-u‖/‖u‖ := by
      exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (by simpa only [abs_sub_comm] using abs_norm_sub_norm_le v u) hu.le)
    _ = _ := by ring
theorem DyadicCube.pair_direction_approximation {d : ℕ} (P Q : DyadicCube d)
    (hP : 0 < P.side) (hQ : Q.side = P.side)
    {g : ℝ} (hg : 0 < g) (hsep : g ≤ ‖P.center-Q.center‖)
    {x y : Space d} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier) (hxy : x ≠ y) :
    ‖‖x-y‖⁻¹ • (x-y) - ‖P.center-Q.center‖⁻¹ • (P.center-Q.center)‖ ≤
      4*Real.sqrt d*P.side/g := by
  have hQp : 0 < Q.side := by rwa [hQ]
  have hδ : ‖(x-y)-(P.center-Q.center)‖ ≤ 2*Real.sqrt d*P.side := by
    have h₁ := P.dist_le hP.le hx (P.center_mem hP)
    have h₂ := Q.dist_le hQp.le hy (Q.center_mem hQp)
    rw [hQ] at h₂
    simpa only [dist_eq_norm,two_mul,mul_add,add_mul] using
      pair_displacement_bound x y P.center Q.center h₁ h₂
  calc
    _ ≤ 2*‖(x-y)-(P.center-Q.center)‖/‖P.center-Q.center‖ :=
      normalized_difference_le _ _ (hg.trans_le hsep) (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
    _ ≤ 2*(2*Real.sqrt d*P.side)/g :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hδ (by norm_num)) hg hsep
    _ = _ := by ring
theorem cell_projection_direction_transfer {d : ℕ}
    (μ : Measure (Space d)) [IsFiniteMeasure μ] (Q : DyadicCube d)
    (hQ : 0 ≤ Q.side) (e f : Space d) {κ w W : ℝ} (hκ : 0 ≤ κ)
    (hef : ‖e-f‖ ≤ κ) (hwidth : w+κ*Real.sqrt d*Q.side ≤ W) :
    ((μ.restrict Q.carrier).prod (μ.restrict Q.carrier))
      {z : Space d × Space d | |inner ℝ e (z.1-z.2)| ≤ w} ≤
    ((μ.restrict Q.carrier).prod (μ.restrict Q.carrier))
      {z : Space d × Space d | |inner ℝ f (z.1-z.2)| ≤ W} := by
  apply measure_mono_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem Q.measurable),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem Q.measurable)] with z hz₁ hz₂
  intro hz
  have hdist := Q.dist_le hQ hz₁ hz₂
  rw [dist_eq_norm] at hdist
  have herr : |inner ℝ (f-e) (z.1-z.2)| ≤ κ*Real.sqrt d*Q.side := by
    calc
      _ ≤ ‖f-e‖*‖z.1-z.2‖ := abs_real_inner_le_norm _ _
      _ ≤ κ*(Real.sqrt d*Q.side) := mul_le_mul
        (by simpa only [norm_sub_rev] using hef) hdist (norm_nonneg _) hκ
      _ = _ := by ring
  have hid : inner ℝ f (z.1-z.2) =
      inner ℝ e (z.1-z.2)+inner ℝ (f-e) (z.1-z.2) := by
    rw [inner_sub_left]; ring
  change |inner ℝ f (z.1-z.2)| ≤ W
  rw [hid]
  exact ((abs_add_le _ _).trans (add_le_add hz herr)).trans hwidth
theorem suffix_witness_projection_transfer {d : ℕ}
    (ν : Measure (Space d)) [IsFiniteMeasure ν] (P Q : DyadicCube d)
    (hP : 0 < P.side) (hQ : Q.side = P.side)
    {g w W : ℝ} (hg : 0 < g) (hsep : g ≤ ‖P.center-Q.center‖)
    {x y : Space d} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier) (hxy : x ≠ y)
    (hwidth : w+4*(d:ℝ)*P.side^2/g ≤ W) :
    ((ν.restrict Q.carrier).prod (ν.restrict Q.carrier))
      {z : Space d × Space d |
        |inner ℝ (‖P.center-Q.center‖⁻¹ • (P.center-Q.center)) (z.1-z.2)| ≤ w} ≤
    ((ν.restrict Q.carrier).prod (ν.restrict Q.carrier))
      {z : Space d × Space d | |inner ℝ (‖x-y‖⁻¹ • (x-y)) (z.1-z.2)| ≤ W} := by
  apply cell_projection_direction_transfer ν Q (by rw [hQ]; exact hP.le) _ _
    (show 0 ≤ 4*Real.sqrt d*P.side/g by positivity)
    (by simpa only [norm_sub_rev] using P.pair_direction_approximation Q hP hQ hg hsep hx hy hxy)
  rw [hQ]
  convert hwidth using 1
  rw [show 4*Real.sqrt (d:ℝ)*P.side/g*Real.sqrt d*P.side =
    4*(Real.sqrt d)^2*P.side^2/g by ring,Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem cellDistance_mass (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (P Q : DyadicCube d) : cellDistance μ ν P Q univ = μ P.carrier*ν Q.carrier := by
  rw [cellDistance,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,
    ← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,Measure.restrict_apply_univ]
theorem cellDistance_bin_witness (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (P Q : DyadicCube d)
    (w : ℝ) (k : ℤ) (hm : cellDistance μ ν P Q (PlanarFalconer.realBin w k) ≠ 0) :
    ∃ x ∈ P.carrier, ∃ y ∈ Q.carrier, dist x y ∈ PlanarFalconer.realBin w k := by
  rw [cellDistance,Measure.map_apply (by fun_prop) (PlanarFalconer.realBin_measurable w k)] at hm
  have hae : ∀ᵐ z ∂(μ.restrict P.carrier).prod (ν.restrict Q.carrier),
      z.1 ∈ P.carrier ∧ z.2 ∈ Q.carrier := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem P.measurable),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem Q.measurable)] with z hx hy
    exact ⟨hx,hy⟩
  obtain ⟨z,hz,hmem⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm (ae_restrict_of_ae hae)
  exact ⟨z.1,hmem.1,z.2,hmem.2,hz⟩
theorem cell_distance_variation (P Q : DyadicCube d) (hP : 0 ≤ P.side)
    (hQ : Q.side = P.side) {x x' y y' : Space d}
    (hx : x ∈ P.carrier) (hx' : x' ∈ P.carrier)
    (hy : y ∈ Q.carrier) (hy' : y' ∈ Q.carrier) :
    |dist x y-dist x' y'| ≤ 2*Real.sqrt d*P.side := by
  have h₁ := P.dist_le hP hx hx'
  have h₂ := Q.dist_le (by rwa [hQ]) hy hy'
  rw [hQ] at h₂
  have hh := dist_dist_dist_le x y x' y'
  rw [Real.dist_eq] at hh
  exact hh.trans ((add_le_add h₁ h₂).trans_eq (by ring))
theorem shared_bin_full_cell_collision
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (P Q P' Q' : DyadicCube d) (hP : 0 ≤ P.side)
    (hQ : Q.side = P.side) (hP' : P'.side = P.side) (hQ' : Q'.side = P.side)
    (α β : Measure ℝ) (hα : α ≤ cellDistance μ ν P Q)
    (hβ : β ≤ cellDistance μ ν P' Q') {w : ℝ} (hw : w ≤ P.side)
    (hbin : ∃ k : ℤ, α (PlanarFalconer.realBin w k) ≠ 0 ∧
      β (PlanarFalconer.realBin w k) ≠ 0) :
    ((cellDistance μ ν P Q).prod (cellDistance μ ν P' Q'))
      {z : ℝ × ℝ | |z.1-z.2| ≤ (1+4*Real.sqrt d)*P.side} =
      (cellDistance μ ν P Q univ)*(cellDistance μ ν P' Q' univ) := by
  obtain ⟨k,hk₁,hk₂⟩ := hbin
  have hfull₁ : cellDistance μ ν P Q (PlanarFalconer.realBin w k) ≠ 0 := by
    intro hz
    exact hk₁ (le_antisymm ((hα _).trans_eq hz) bot_le)
  have hfull₂ : cellDistance μ ν P' Q' (PlanarFalconer.realBin w k) ≠ 0 := by
    intro hz
    exact hk₂ (le_antisymm ((hβ _).trans_eq hz) bot_le)
  obtain ⟨x,hx,y,hy,hxy⟩ := cellDistance_bin_witness μ ν P Q w k hfull₁
  obtain ⟨x',hx',y',hy',hx'y'⟩ := cellDistance_bin_witness μ ν P' Q' w k hfull₂
  have hdist := PlanarFalconer.realBin_diameter w k hxy hx'y'
  have hmem (A B : DyadicCube d) :
      ∀ᵐ z ∂(μ.restrict A.carrier).prod (ν.restrict B.carrier),
        z.1 ∈ A.carrier ∧ z.2 ∈ B.carrier := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem A.measurable),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem B.measurable)] with z hz₁ hz₂
    exact ⟨hz₁,hz₂⟩
  have hgood : ∀ᵐ z ∂((μ.restrict P.carrier).prod (ν.restrict Q.carrier)).prod
      ((μ.restrict P'.carrier).prod (ν.restrict Q'.carrier)),
      |dist z.1.1 z.1.2-dist z.2.1 z.2.2| ≤ (1+4*Real.sqrt d)*P.side := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hmem P Q),
      Measure.quasiMeasurePreserving_snd.ae (hmem P' Q')] with z hz hz'
    have h₁ := cell_distance_variation P Q hP hQ hz.1 hx hz.2 hy
    have h₂ := cell_distance_variation P' Q' (by rwa [hP'])
      (hQ'.trans hP'.symm) hz'.1 hx' hz'.2 hy'
    rw [hP'] at h₂
    obtain ⟨h₁l,h₁r⟩ := abs_le.mp h₁
    obtain ⟨h₂l,h₂r⟩ := abs_le.mp h₂
    obtain ⟨h₃l,h₃r⟩ := abs_le.mp hdist
    apply abs_le.mpr
    constructor <;> nlinarith
  rw [cellDistance,cellDistance,Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_apply (by fun_prop) (by measurability)]
  change (((μ.restrict P.carrier).prod (ν.restrict Q.carrier)).prod
      ((μ.restrict P'.carrier).prod (ν.restrict Q'.carrier)))
      {z | |dist z.1.1 z.1.2-dist z.2.1 z.2.2| ≤ (1+4*Real.sqrt d)*P.side} = _
  have hae : ({z : (Space d × Space d) × (Space d × Space d) | |dist z.1.1 z.1.2-dist z.2.1 z.2.2| ≤ (1+4*Real.sqrt d)*P.side} : Set _) =ᵐ[((μ.restrict P.carrier).prod (ν.restrict Q.carrier)).prod ((μ.restrict P'.carrier).prod (ν.restrict Q'.carrier))] univ := hgood.mono fun z hz => propext ⟨fun _ => trivial, fun _ => hz⟩
  rw [measure_congr hae,← univ_prod_univ,Measure.prod_prod]
  simp only [Measure.map_apply (continuous_fst.dist continuous_snd).measurable
    MeasurableSet.univ,preimage_univ]
theorem finite_suffix_cell_comparison {ι : Type} (S : Finset ι)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (P Q : ι → DyadicCube d) (e : ι → Space d)
    (α : ι → Measure ℝ) [∀ i, IsFiniteMeasure (α i)]
    {s w : ℝ} (hs : 0 ≤ s) (hw : 0 < w) (hws : w ≤ s)
    (hP : ∀ i ∈ S, (P i).side = s) (hQ : ∀ i ∈ S, (Q i).side = s)
    (hα : ∀ i ∈ S, α i ≤ cellDistance μ ν (P i) (Q i))
    (haff : ∀ i ∈ S, ∀ x ∈ (P i).carrier, ∀ y ∈ (Q i).carrier,
      |dist x y-inner ℝ (e i) (x-y)| ≤ w)
    (F : ℝ≥0∞)
    (hproj : ∀ i ∈ S, ((ν.restrict (Q i).carrier).prod (ν.restrict (Q i).carrier))
      {z : Space d × Space d | |inner ℝ (e i) (z.1-z.2)| ≤ w} ≤
        F*(ν (Q i).carrier)^2) :
    (PlanarFalconer.binL2Norm (∑ i ∈ S, α i) w)^2 ≤
      (((PlanarFalconer.bandOffsets 3).card : ℝ≥0∞)*F) *
        ((∑ i ∈ S, cellDistance μ ν (P i) (Q i)).prod
          (∑ i ∈ S, cellDistance μ ν (P i) (Q i)))
          {z : ℝ × ℝ | |z.1-z.2| ≤ (1+4*Real.sqrt d)*s} := by
  apply PlanarFalconer.finite_bin_collision_comparison S α
    (fun i => cellDistance μ ν (P i) (Q i)) w _ _
  · intro i hi
    have hlocal := local_distance_collision_bound μ ν (P i) (Q i) (e i) hw
      (haff i hi) (hproj i hi)
    rw [pow_two,PlanarFalconer.binL2Norm_mul_self]
    apply (PlanarFalconer.real_bin_collision_bound (α i) hw).trans
    apply (Measure.prod_mono (hα i hi) (hα i hi) _).trans
    rw [cellDistance,Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_apply (by fun_prop) (by measurability)]
    apply hlocal.trans_eq
    change μ (P i).carrier ^ 2 *
      (((PlanarFalconer.bandOffsets 3).card : ℝ≥0∞) * (F * ν (Q i).carrier ^ 2)) =
      (((PlanarFalconer.bandOffsets 3).card : ℝ≥0∞) * F) *
        (cellDistance μ ν (P i) (Q i) univ)^2
    rw [cellDistance_mass]
    ring
  · intro i hi j hj hbin
    have hP0 : 0 ≤ (P i).side := by rwa [hP i hi]
    have he := shared_bin_full_cell_collision μ ν (P i) (Q i) (P j) (Q j) hP0
      ((hQ i hi).trans (hP i hi).symm)
      ((hP j hj).trans (hP i hi).symm)
      ((hQ j hj).trans (hP i hi).symm)
      (α i) (α j) (hα i hi) (hα j hj) (by rwa [hP i hi]) hbin
    simpa only [hP i hi] using he
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d : ℕ}
theorem testedCellPair_eq_zero (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (P Q : DyadicCube d)
    (G : Set (Space d × Space d)) (hG : MeasurableSet G)
    (hw : ¬ ∃ x ∈ P.carrier, ∃ y ∈ Q.carrier, (x,y) ∈ G) :
    testedCellPair μ ν P Q G = 0 := by
  apply Measure.restrict_eq_zero.mpr
  rw [Measure.prod_restrict,Measure.restrict_apply hG]
  have he : G ∩ (P.carrier ×ˢ Q.carrier) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hw ⟨z.1,hz.2.1,z.2,hz.2.2,hz.1⟩
  rw [he,measure_empty]
theorem testedCellPair_split (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (P Q : DyadicCube d)
    (n : ℕ) (G : Set (Space d × Space d)) (hG : MeasurableSet G) :
    testedCellPair μ ν P Q G =
      ∑ c ∈ retainedCellPairs μ ν P Q n G,
        testedCellPair μ ν (P.descendant c.1) (Q.descendant c.2) G := by
  rw [testedCellPair,P.restrict_occupiedPaths μ n,Q.restrict_occupiedPaths ν n,
    PlanarFalconer.finite_measure_prod_sum]
  rw [← Finset.sum_product (P.occupiedPaths μ n) (Q.occupiedPaths ν n)
    (fun c : List (Fin d → Bool) × List (Fin d → Bool) =>
      (μ.restrict (P.descendant c.1).carrier).prod (ν.restrict (Q.descendant c.2).carrier)),
    PlanarFalconer.finite_measure_restrict_sum]
  change (∑ c ∈ P.occupiedPaths μ n ×ˢ Q.occupiedPaths ν n,
      testedCellPair μ ν (P.descendant c.1) (Q.descendant c.2) G) = _
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro c hc hn
  apply testedCellPair_eq_zero μ ν _ _ G hG
  intro hw
  exact hn (Finset.mem_filter.mpr ⟨hc,hw⟩)
theorem testedCellDistance_split (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (P Q : DyadicCube d)
    (n : ℕ) (G : Set (Space d × Space d)) (hG : MeasurableSet G) :
    testedCellDistance μ ν P Q G =
      ∑ c ∈ retainedCellPairs μ ν P Q n G,
        testedCellDistance μ ν (P.descendant c.1) (Q.descendant c.2) G := by
  rw [testedCellDistance,testedCellPair_split μ ν P Q n G hG,
    Measure.map_finset_sum (by fun_prop)]
  rfl
theorem testedCellDistance_le (μ ν : Measure (Space d))
    (P Q : DyadicCube d) (G : Set (Space d × Space d)) :
    testedCellDistance μ ν P Q G ≤ cellDistance μ ν P Q := by
  exact Measure.map_mono Measure.restrict_le_self (by fun_prop)
theorem full_retained_distance_le (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (P Q : DyadicCube d)
    (n : ℕ) (G H : Set (Space d × Space d))
    (hcover : ∀ c ∈ retainedCellPairs μ ν P Q n G,
      (P.descendant c.1).carrier ×ˢ (Q.descendant c.2).carrier ⊆ H) :
    (∑ c ∈ retainedCellPairs μ ν P Q n G,
      cellDistance μ ν (P.descendant c.1) (Q.descendant c.2)) ≤
        testedCellDistance μ ν P Q H := by
  have he (c : List (Fin d → Bool) × List (Fin d → Bool))
      (hc : c ∈ retainedCellPairs μ ν P Q n G) :
      cellDistance μ ν (P.descendant c.1) (Q.descendant c.2) =
        testedCellDistance μ ν (P.descendant c.1) (Q.descendant c.2) H := by
    unfold cellDistance testedCellDistance testedCellPair
    rw [Measure.prod_restrict,Measure.restrict_restrict'
      ((P.descendant c.1).measurable.prod (Q.descendant c.2).measurable),
      inter_eq_right.mpr (hcover c hc)]
  rw [Finset.sum_congr rfl he]
  unfold testedCellDistance
  rw [← Measure.map_finset_sum (by fun_prop)]
  apply Measure.map_mono _ (by fun_prop)
  unfold testedCellPair
  rw [P.restrict_occupiedPaths μ n,Q.restrict_occupiedPaths ν n,
    PlanarFalconer.finite_measure_prod_sum,
    ← Finset.sum_product (P.occupiedPaths μ n) (Q.occupiedPaths ν n)
      (fun c : List (Fin d → Bool) × List (Fin d → Bool) =>
        (μ.restrict (P.descendant c.1).carrier).prod (ν.restrict (Q.descendant c.2).carrier)),
    PlanarFalconer.finite_measure_restrict_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => bot_le)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem tested_suffix_collision_bound
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (P Q : DyadicCube d) (n : ℕ) (G H : Set (Space d × Space d))
    (hG : MeasurableSet G) (hP : 0 < P.side) (hQ : Q.side = P.side)
    {g w W : ℝ} (hg : 0 < g) (hw : 0 < w)
    (hws : w ≤ P.side/(2:ℝ)^n)
    (hsmall : 2*(d:ℝ)*(P.side/(2:ℝ)^n)^2/g ≤ w)
    (hwidth : w+4*(d:ℝ)*(P.side/(2:ℝ)^n)^2/g ≤ W)
    (hsep : ∀ c ∈ retainedCellPairs μ ν P Q n G,
      g ≤ ‖(P.descendant c.1).center-(Q.descendant c.2).center‖)
    (F : ℝ≥0∞)
    (hproj : ∀ c ∈ retainedCellPairs μ ν P Q n G,
      ∃ x ∈ (P.descendant c.1).carrier, ∃ y ∈ (Q.descendant c.2).carrier,
        x ≠ y ∧ ((ν.restrict (Q.descendant c.2).carrier).prod
          (ν.restrict (Q.descendant c.2).carrier))
          {z : Space d × Space d | |inner ℝ (‖x-y‖⁻¹ • (x-y)) (z.1-z.2)| ≤ W} ≤
            F*(ν (Q.descendant c.2).carrier)^2)
    (hchild : ∀ c ∈ retainedCellPairs μ ν P Q n G,
      (P.descendant c.1).carrier ×ˢ (Q.descendant c.2).carrier ⊆ H)
    (C : ℝ) :
    ((testedCellDistance μ ν P Q G).prod (testedCellDistance μ ν P Q G))
      {z : ℝ × ℝ | |z.1-z.2| ≤ C*w} ≤
    (((PlanarFalconer.bandOffsets C).card : ℝ≥0∞) *
      ((PlanarFalconer.bandOffsets 3).card : ℝ≥0∞) * F) *
      ((testedCellDistance μ ν P Q H).prod (testedCellDistance μ ν P Q H))
        {z : ℝ × ℝ | |z.1-z.2| ≤ (1+4*Real.sqrt d)*(P.side/(2:ℝ)^n)} := by
  let S := retainedCellPairs μ ν P Q n G
  let P' := fun c : List (Fin d → Bool) × List (Fin d → Bool) => P.descendant c.1
  let Q' := fun c : List (Fin d → Bool) × List (Fin d → Bool) => Q.descendant c.2
  let e := fun c => ‖(P' c).center-(Q' c).center‖⁻¹ • ((P' c).center-(Q' c).center)
  have hlen (c) (hc : c ∈ S) : c.1.length = n ∧ c.2.length = n := by
    obtain ⟨hc,_⟩ := Finset.mem_filter.mp hc
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hc
    exact ⟨(mem_cubePaths d n c.1).mp (Finset.mem_filter.mp h₁).1,
      (mem_cubePaths d n c.2).mp (Finset.mem_filter.mp h₂).1⟩
  have hs₁ (c) (hc : c ∈ S) : (P' c).side = P.side/(2:ℝ)^n := by
    dsimp only [P']
    rw [P.descendant_side,(hlen c hc).1]
  have hs₂ (c) (hc : c ∈ S) : (Q' c).side = P.side/(2:ℝ)^n := by
    dsimp only [Q']
    rw [Q.descendant_side,(hlen c hc).2,hQ]
  have hspos (c) (hc : c ∈ S) : 0 < (P' c).side := by rw [hs₁ c hc]; positivity
  have hside (c) (hc : c ∈ S) : (Q' c).side = (P' c).side :=
    (hs₂ c hc).trans (hs₁ c hc).symm
  have hp (c) (hc : c ∈ S) :
      ((ν.restrict (Q' c).carrier).prod (ν.restrict (Q' c).carrier))
        {z : Space d × Space d | |inner ℝ (e c) (z.1-z.2)| ≤ w} ≤
          F*(ν (Q' c).carrier)^2 := by
    obtain ⟨x,hx,y,hy,hxy,hxyproj⟩ := hproj c hc
    apply le_trans _ hxyproj
    exact suffix_witness_projection_transfer ν (P' c) (Q' c) (hspos c hc) (hside c hc)
      hg (hsep c hc) hx hy hxy (by simpa only [hs₁ c hc] using hwidth)
  have hbin := finite_suffix_cell_comparison S μ ν P' Q' e
    (fun c => testedCellDistance μ ν (P' c) (Q' c) G)
    (show 0 ≤ P.side/(2:ℝ)^n by positivity) hw hws hs₁ hs₂
    (fun c _ => testedCellDistance_le μ ν (P' c) (Q' c) G)
    (fun c hc x hx y hy =>
      ((P' c).distance_linearization (Q' c) (hspos c hc) (hside c hc) hg (hsep c hc) hx hy).trans
        (by simpa only [hs₁ c hc] using hsmall)) F hp
  have hcoarse := full_retained_distance_le μ ν P Q n G H hchild
  have hfine := PlanarFalconer.real_bin_shifted_band_bound
    (testedCellDistance μ ν P Q G) (testedCellDistance μ ν P Q G) hw C 0
  simp only [sub_zero,← pow_two] at hfine
  change (PlanarFalconer.binL2Norm
    (∑ c ∈ retainedCellPairs μ ν P Q n G,
      testedCellDistance μ ν (P.descendant c.1) (Q.descendant c.2) G) w)^2 ≤ _ at hbin
  rw [← testedCellDistance_split μ ν P Q n G hG] at hbin
  apply (hfine.trans (mul_le_mul' le_rfl hbin)).trans
  have hh := mul_le_mul' (le_refl
    (((PlanarFalconer.bandOffsets C).card : ℝ≥0∞) *
      ((PlanarFalconer.bandOffsets 3).card : ℝ≥0∞) * F))
    (Measure.prod_mono hcoarse hcoarse
      {z : ℝ × ℝ | |z.1-z.2| ≤ (1+4*Real.sqrt d)*(P.side/(2:ℝ)^n)})
  simpa only [mul_assoc,S,P',Q'] using hh
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open PlanarFalconer (PolicyDescriptor descriptorAnchor descriptorLength)
variable {d : ℕ}
theorem DyadicCube.mem_ancestor (Q : DyadicCube d) (P : List (Fin d → Bool))
    (g : ℕ) {x : Space d} (hx : x ∈ (Q.descendant P).carrier) :
    x ∈ (Q.descendant (P.take g)).carrier := by
  rw [← List.take_append_drop g P, Q.descendant_append] at hx
  exact (Q.descendant (P.take g)).descendant_subset (P.drop g) hx
theorem descriptorEndpointGood_reached (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor)
    (P : List (Fin d → Bool)) (hg : descriptorAnchor b ≤ P.length)
    {x y : Space d} (hx : x ∈ (Q.descendant P).carrier)
    (hy : y ∈ (Q.descendant P).carrier) (w : Sphere d) :
    (x,w) ∈ descriptorEndpointGood Q ρ m N σ J i b ↔
      (y,w) ∈ descriptorEndpointGood Q ρ m N σ J i b := by
  have hl : (P.take (descriptorAnchor b)).length = descriptorAnchor b := by
    rw [List.length_take, Nat.min_eq_left hg]
  rw [descriptorEndpointGood_on_cell Q ρ m N σ J i b _ hl
    (Q.mem_ancestor P _ hx), descriptorEndpointGood_on_cell Q ρ m N σ J i b _ hl
    (Q.mem_ancestor P _ hy)]
theorem retained_projection_test (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i a p t : ℕ) (hap : a ≤ p)
    (X Y : List (Fin d → Bool)) (hY : Y.length = a)
    (B : Finset PolicyDescriptor) (hb : PolicyDescriptor.projection p t ∈ B)
    (G : Set (Space d × Space d))
    (hG : G ⊆ descriptorPairTests w₀ Q ρ m N σ J i B)
    (hne : ∀ x ∈ (Q.descendant X).carrier, ∀ y ∈ (Q.descendant Y).carrier, x ≠ y) :
    ∀ c ∈ retainedCellPairs ρ ρ (Q.descendant X) (Q.descendant Y) (p-a) G,
      ∃ x ∈ ((Q.descendant X).descendant c.1).carrier,
        ∃ y ∈ ((Q.descendant Y).descendant c.2).carrier, x ≠ y ∧
        ((ρ.restrict ((Q.descendant Y).descendant c.2).carrier).prod
          (ρ.restrict ((Q.descendant Y).descendant c.2).carrier))
          {z : Space d × Space d |
            |inner ℝ (‖x-y‖⁻¹ • (x-y)) (z.1-z.2)| ≤ angularTestWidth N σ J i t} ≤
          ENNReal.ofReal ((1/(2:ℝ)^(t-p))*((2:ℝ)^N)^(
            Regularization.profileDrop m N ((d:ℝ)/2) p t+1000*((d:ℝ)+1)*σ)) *
              (ρ ((Q.descendant Y).descendant c.2).carrier)^2 := by
  intro c hc
  obtain ⟨hocc,x,hx,y,hy,hxy⟩ := Finset.mem_filter.mp hc
  have hlen : c.2.length = p-a :=
    (mem_cubePaths _ _ _).mp (Finset.mem_filter.mp (Finset.mem_product.mp hocc).2).1
  have hanchor : (Y++c.2).length = descriptorAnchor (.projection p t) := by
    simp only [List.length_append,hY,hlen,descriptorAnchor]
    omega
  have hy' : y ∈ (Q.descendant (Y++c.2)).carrier := by
    simpa only [Q.descendant_append] using hy
  have hgood := ((hG hxy) (.projection p t) hb).2
  have htest := (descriptorEndpointGood_on_cell Q ρ m N σ J i (.projection p t)
    (Y++c.2) hanchor hy' (normalizeToSphere w₀ (x-y))).mp hgood
  have hbound := descriptor_projection_original_bound Q ρ m N σ J i p t
    (Y++c.2) (normalizeToSphere w₀ (x-y)) htest
  have hneq : x ≠ y := hne x ((Q.descendant X).descendant_subset c.1 hx)
    y ((Q.descendant Y).descendant_subset c.2 hy)
  refine ⟨x,hx,y,hy,hneq,?_⟩
  simpa only [Q.descendant_append,normalizeToSphere_coe_of_ne w₀
    (sub_ne_zero.mpr hneq),NormedSpace.normalize] using hbound
theorem DyadicCube.pair_ne_of_separation (P Q : DyadicCube d)
    (hP : 0 < P.side) (hQ : Q.side = P.side)
    {g : ℝ} (hsep : g ≤ ‖P.center-Q.center‖)
    (hsmall : 2*Real.sqrt d*P.side < g)
    {x y : Space d} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier) : x ≠ y := by
  have hQp : 0 < Q.side := by rwa [hQ]
  have h₁ := P.dist_le hP.le hx (P.center_mem hP)
  have h₂ := Q.dist_le hQp.le hy (Q.center_mem hQp)
  rw [hQ] at h₂
  have hδ : ‖(x-y)-(P.center-Q.center)‖ ≤ 2*Real.sqrt d*P.side := by
    simpa only [dist_eq_norm,two_mul,mul_add,add_mul] using
      pair_displacement_bound x y P.center Q.center h₁ h₂
  intro he
  rw [he,sub_self,zero_sub,norm_neg] at hδ
  linarith
theorem DyadicCube.pair_sphere_direction_dist (w₀ : Sphere d) (P Q : DyadicCube d)
    (hP : 0 < P.side) (hQ : Q.side = P.side)
    {g : ℝ} (hg : 0 < g) (hsep : g ≤ ‖P.center-Q.center‖)
    (hsmall : 2*Real.sqrt d*P.side < g)
    {x y x' y' : Space d} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier)
    (hx' : x' ∈ P.carrier) (hy' : y' ∈ Q.carrier) :
    dist (normalizeToSphere w₀ (x-y)) (normalizeToSphere w₀ (x'-y')) ≤
      8*Real.sqrt d*P.side/g := by
  have hxy := P.pair_ne_of_separation Q hP hQ hsep hsmall hx hy
  have hxy' := P.pair_ne_of_separation Q hP hQ hsep hsmall hx' hy'
  rw [Subtype.dist_eq,dist_eq_norm,normalizeToSphere_coe_of_ne w₀ (sub_ne_zero.mpr hxy),
    normalizeToSphere_coe_of_ne w₀ (sub_ne_zero.mpr hxy')]
  change ‖‖x-y‖⁻¹ • (x-y)-‖x'-y'‖⁻¹ • (x'-y')‖ ≤ _
  calc
    _ ≤ ‖‖x-y‖⁻¹ • (x-y)-‖P.center-Q.center‖⁻¹ • (P.center-Q.center)‖ +
        ‖‖P.center-Q.center‖⁻¹ • (P.center-Q.center)-‖x'-y'‖⁻¹ • (x'-y')‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 4*Real.sqrt d*P.side/g+4*Real.sqrt d*P.side/g :=
      add_le_add (P.pair_direction_approximation Q hP hQ hg hsep hx hy hxy)
        (by simpa only [norm_sub_rev] using
          P.pair_direction_approximation Q hP hQ hg hsep hx' hy' hxy')
    _ = _ := by ring
theorem uniform_full_cell_tests_of_witness {σ : ℝ} (hσ : 0 < σ)
    {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube d), Q.side = 1 →
      ∀ (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (m : ℝ → ℝ)
        (B : Finset PolicyDescriptor), (∀ b ∈ B, descriptorValid N b) →
      ∀ (p : ℕ) (X Y : List (Fin d → Bool)), X.length = p → Y.length = p →
      (∀ b ∈ B, descriptorAnchor b ≤ p) →
      ∀ (g : ℝ), 0 < g → g ≤ ‖(Q.descendant X).center-(Q.descendant Y).center‖ →
      2*Real.sqrt d*(Q.descendant X).side < g →
      (∀ b ∈ B, 8*Real.sqrt d*(Q.descendant X).side/g ≤
        angularTestRadius N σ (descriptorLength b)) →
      ∀ (i : ℕ) (w₀ : Sphere d) (x y : Space d),
      x ∈ (Q.descendant X).carrier → y ∈ (Q.descendant Y).carrier →
      (x,y) ∈ descriptorPairTests w₀ Q ρ m N σ J i B →
      (Q.descendant X).carrier ×ˢ (Q.descendant Y).carrier ⊆
        descriptorPairTests w₀ Q ρ m N σ J (i+1) B := by
  obtain ⟨N₀,h₀⟩ := uniform_descriptorEndpointGood_buffer (d := d) hσ hJ
  refine ⟨N₀,?_⟩
  intro N hN Q hQ ρ _ m B hB p X Y hX hY hanchor g hg hsep hsmall hrad i w₀ x y hx hy hgood
  have hQp : 0 < Q.side := by rw [hQ]; norm_num
  have hside : (Q.descendant Y).side = (Q.descendant X).side := by
    rw [Q.descendant_side,Q.descendant_side,hX,hY]
  intro z hz b hb
  have hdist := (Q.descendant X).pair_sphere_direction_dist w₀ (Q.descendant Y)
    (Q.descendant_side_pos hQp X) hside hg hsep hsmall hx hy hz.1 hz.2
  constructor
  · apply h₀ N hN Q hQ ρ m b (hB b hb) i z.1
      (normalizeToSphere w₀ (x-y)) (normalizeToSphere w₀ (z.1-z.2))
      (hdist.trans (hrad b hb))
    exact (descriptorEndpointGood_reached Q ρ m N σ J i b X
      (by rw [hX]; exact hanchor b hb) hx hz.1 _).mp (hgood b hb).1
  · apply h₀ N hN Q hQ ρ m b (hB b hb) i z.2
      (normalizeToSphere w₀ (x-y)) (normalizeToSphere w₀ (z.1-z.2))
      (hdist.trans (hrad b hb))
    exact (descriptorEndpointGood_reached Q ρ m N σ J i b Y
      (by rw [hY]; exact hanchor b hb) hy hz.2 _).mp (hgood b hb).2
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem sqrt_dimension_le (d : ℕ) : Real.sqrt (d : ℝ) ≤ (d : ℝ)+1 := by
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · nlinarith [sq_nonneg (d : ℝ),Nat.cast_nonneg (α := ℝ) d]
theorem dyadic_side_le_radius {σ : ℝ} (hσ : 0 ≤ σ) (N L : ℕ) :
    1/(2:ℝ)^L ≤ angularTestRadius N σ L := by
  apply le_min
  · exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  · exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity))
theorem suffix_linearization_scale (d : ℕ) {a p t : ℕ} (hapt : a+t ≤ 2*p) :
    2*(d:ℝ)*(1/(2:ℝ)^p)^2/(100*((d:ℝ)+1)/(2:ℝ)^a) ≤ 1/(2:ℝ)^t := by
  have hc : 2*(d:ℝ)/(100*((d:ℝ)+1)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) d])
  calc
    _ = (2*(d:ℝ)/(100*((d:ℝ)+1))) *
        ((1/(2:ℝ)^p)^2/(1/(2:ℝ)^a)) := by field_simp
    _ ≤ 1*((1/(2:ℝ)^p)^2/(1/(2:ℝ)^a)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by simpa only [one_mul] using dyadic_suffix_error hapt
theorem suffix_direction_small (d : ℕ) {a p : ℕ} (hap : a ≤ p) :
    2*Real.sqrt d*(1/(2:ℝ)^p) < 100*((d:ℝ)+1)/(2:ℝ)^a := by
  calc
    _ ≤ 2*((d:ℝ)+1)*(1/(2:ℝ)^a) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_dimension_le d) (by norm_num))
        (dyadic_side_mono hap) (by positivity) (by positivity)
    _ < 100*((d:ℝ)+1)/(2:ℝ)^a := by
      have hp : 0 < ((d:ℝ)+1)/(2:ℝ)^a := by positivity
      calc
        _ = 2*(((d:ℝ)+1)/(2:ℝ)^a) := by ring
        _ < 100*(((d:ℝ)+1)/(2:ℝ)^a) := mul_lt_mul_of_pos_right (by norm_num) hp
        _ = _ := by ring
theorem suffix_direction_buffer (d : ℕ) {σ : ℝ} (hσ : 0 ≤ σ)
    (N : ℕ) {a p L : ℕ} (hap : a ≤ p) (hL : L ≤ p-a) :
    8*Real.sqrt d*(1/(2:ℝ)^p)/(100*((d:ℝ)+1)/(2:ℝ)^a) ≤
      angularTestRadius N σ L := by
  have hc : 8*Real.sqrt d/(100*((d:ℝ)+1)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by
      have hs := sqrt_dimension_le d
      nlinarith [Nat.cast_nonneg (α := ℝ) d])
  have hp : (2:ℝ)^a*(2:ℝ)^(p-a) = (2:ℝ)^p := by
    rw [← pow_add,Nat.add_sub_of_le hap]
  calc
    _ = (8*Real.sqrt d/(100*((d:ℝ)+1)))*(1/(2:ℝ)^(p-a)) := by
      rw [← hp]
      field_simp
    _ ≤ 1/(2:ℝ)^(p-a) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc
        (by positivity : 0 ≤ 1/(2:ℝ)^(p-a))
    _ ≤ 1/(2:ℝ)^L := dyadic_side_mono hL
    _ ≤ _ := dyadic_side_le_radius hσ N L
theorem uniform_suffix_witness_width (d : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a p t : ℕ, a+t ≤ 2*p → ∀ i ≤ J,
      1/(2:ℝ)^t+4*(d:ℝ)*(1/(2:ℝ)^p)^2/(100*((d:ℝ)+1)/(2:ℝ)^a) ≤
        angularTestWidth N σ J i t := by
  obtain ⟨N₀,h₀⟩ := uniform_suffix_test_width hσ hJ 1
    (4*(d:ℝ)/(100*((d:ℝ)+1))) (by positivity)
  refine ⟨N₀,?_⟩
  intro N hN a p t hapt i hi
  convert h₀ N hN a p t hapt i hi using 1 <;> (first | rfl | field_simp)
theorem DyadicCube.separated_pairs_lower {d : ℕ} (P Q : DyadicCube d)
    (hP : 0 < P.side) (hQ : Q.side = P.side)
    (hsep : 125*((d:ℝ)+1)*P.side ≤ ‖P.center-Q.center‖)
    {x y : Space d} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier) :
    100*((d:ℝ)+1)*P.side ≤ ‖x-y‖ := by
  have hQp : 0 < Q.side := by rwa [hQ]
  have h₁ := P.dist_le hP.le hx (P.center_mem hP)
  have h₂ := Q.dist_le hQp.le hy (Q.center_mem hQp)
  rw [hQ] at h₂
  have hδ : ‖(x-y)-(P.center-Q.center)‖ ≤ 2*Real.sqrt d*P.side := by
    simpa only [dist_eq_norm,two_mul,mul_add,add_mul] using
      pair_displacement_bound x y P.center Q.center h₁ h₂
  have hnorm : ‖P.center-Q.center‖ ≤ ‖x-y‖+‖(x-y)-(P.center-Q.center)‖ := by
    have he : P.center-Q.center = (x-y)-((x-y)-(P.center-Q.center)) := by abel
    calc
      _ = ‖(x-y)-((x-y)-(P.center-Q.center))‖ := congrArg norm he
      _ ≤ _ := norm_sub_le _ _
  have hs := mul_le_mul_of_nonneg_right (sqrt_dimension_le d) hP.le
  nlinarith [Nat.cast_nonneg (α := ℝ) d]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open PlanarFalconer (PolicyDescriptor descriptorAnchor descriptorLength)
variable {d : ℕ}
theorem suffix_policy_projection_mem (A : ℕ → ℝ) {N q a t : ℕ}
    (ht : t ≤ N) (hw : a+100*q < t)
    (hs : a+t < 2*PlanarFalconer.policyDepth A N q a t) :
    PolicyDescriptor.projection (PlanarFalconer.policyDepth A N q a t) t ∈
      PlanarFalconer.policyDescriptorList A N q a t := by
  apply Finset.mem_biUnion.mpr
  refine ⟨(a,t),?_,?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,
      le_rfl,le_rfl,hw⟩
  · apply Finset.mem_union_right
    simp [hs]
theorem policy_descriptor_end_bounds (A : ℕ → ℝ) {N q a t : ℕ} (hq : 0 < q)
    {b : PolicyDescriptor} (hb : b ∈ PlanarFalconer.policyDescriptorList A N q a t) :
    descriptorAnchor b ≤ t ∧ descriptorLength b ≤ t-a := by
  obtain ⟨u,v,hau,hvt,_,_,_,hleft,hright⟩ := PlanarFalconer.policyDescriptor_origin A hq hb
  omega
theorem uniform_policy_suffix_collision {σ : ℝ} (hσ : 0 < σ)
    {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube d), Q.side = 1 →
      ∀ (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (m : ℝ → ℝ) (A : ℕ → ℝ)
        (q a p t i : ℕ), 0 < q → t ≤ N → a+100*q < t →
        p = PlanarFalconer.policyDepth A N q a t → a+t < 2*p → i ≤ J →
      ∀ (w₀ : Sphere d) (X Y : List (Fin d → Bool)), X.length = a → Y.length = a →
      125*((d:ℝ)+1)*(Q.descendant X).side ≤
        ‖(Q.descendant X).center-(Q.descendant Y).center‖ →
      ((testedCellDistance ρ ρ (Q.descendant X) (Q.descendant Y)
          (policyTestPairs w₀ Q ρ m A N σ J i q a t)).prod
        (testedCellDistance ρ ρ (Q.descendant X) (Q.descendant Y)
          (policyTestPairs w₀ Q ρ m A N σ J i q a t)))
        {z : ℝ × ℝ | |z.1-z.2| ≤ (100*((d:ℝ)+1))/(2:ℝ)^t} ≤
      (((PlanarFalconer.bandOffsets (100*((d:ℝ)+1))).card : ℝ≥0∞) *
        ((PlanarFalconer.bandOffsets 3).card : ℝ≥0∞) *
        ENNReal.ofReal ((1/(2:ℝ)^(t-p))*((2:ℝ)^N)^(
          Regularization.profileDrop m N ((d:ℝ)/2) p t+1000*((d:ℝ)+1)*σ))) *
      ((testedCellDistance ρ ρ (Q.descendant X) (Q.descendant Y)
          (policyTestPairs w₀ Q ρ m A N σ J (i+1) q a p)).prod
        (testedCellDistance ρ ρ (Q.descendant X) (Q.descendant Y)
          (policyTestPairs w₀ Q ρ m A N σ J (i+1) q a p)))
        {z : ℝ × ℝ | |z.1-z.2| ≤ (100*((d:ℝ)+1))/(2:ℝ)^p} := by
  obtain ⟨N₁,h₁⟩ := uniform_suffix_witness_width d hσ hJ
  obtain ⟨N₂,h₂⟩ := uniform_full_cell_tests_of_witness (d := d) hσ hJ
  refine ⟨max N₁ N₂,?_⟩
  intro N hN Q hQ ρ _ m A q a p t i hq htN hwide hp hapt hi w₀ X Y hX hY hsep
  have hne := PlanarFalconer.policyBlocks_nonempty hq htN hwide
  have hpi := PlanarFalconer.policyDepth_interior A hq hne
  rw [← hp] at hpi
  have hap : a ≤ p := by omega
  have hpt : p ≤ t := by omega
  have hQp : 0 < Q.side := by rw [hQ]; norm_num
  have hPX : (Q.descendant X).side = 1/(2:ℝ)^a := by rw [Q.descendant_side,hX,hQ]
  have hPY : (Q.descendant Y).side = (Q.descendant X).side := by
    rw [Q.descendant_side,Q.descendant_side,hX,hY]
  have hsmallSide : (Q.descendant X).side/(2:ℝ)^(p-a) = 1/(2:ℝ)^p := by
    rw [hPX,div_div,← pow_add,Nat.add_sub_of_le hap]
  let G := policyTestPairs w₀ Q ρ m A N σ J i q a t
  let H := policyTestPairs w₀ Q ρ m A N σ J (i+1) q a p
  let g := 100*((d:ℝ)+1)/(2:ℝ)^a
  have hg : 0 < g := by dsimp [g]; positivity
  have hpoints {x y : Space d} (hx : x ∈ (Q.descendant X).carrier)
      (hy : y ∈ (Q.descendant Y).carrier) : g ≤ ‖x-y‖ := by
    simpa only [g,hPX,div_eq_mul_inv,one_mul] using
      (Q.descendant X).separated_pairs_lower (Q.descendant Y)
        (Q.descendant_side_pos hQp X) hPY hsep hx hy
  have hlength (c : List (Fin d → Bool) × List (Fin d → Bool))
      (hc : c ∈ retainedCellPairs ρ ρ (Q.descendant X) (Q.descendant Y) (p-a) G) :
      c.1.length = p-a ∧ c.2.length = p-a := by
    obtain ⟨hc,_⟩ := Finset.mem_filter.mp hc
    exact ⟨(mem_cubePaths _ _ _).mp (Finset.mem_filter.mp (Finset.mem_product.mp hc).1).1,
      (mem_cubePaths _ _ _).mp (Finset.mem_filter.mp (Finset.mem_product.mp hc).2).1⟩
  have hcenters (c) (hc : c ∈ retainedCellPairs ρ ρ (Q.descendant X) (Q.descendant Y) (p-a) G) :
      g ≤ ‖((Q.descendant X).descendant c.1).center-((Q.descendant Y).descendant c.2).center‖ :=
    hpoints ((Q.descendant X).descendant_subset c.1
      (((Q.descendant X).descendant c.1).center_mem
        ((Q.descendant X).descendant_side_pos (Q.descendant_side_pos hQp X) c.1)))
      ((Q.descendant Y).descendant_subset c.2
        (((Q.descendant Y).descendant c.2).center_mem
          ((Q.descendant Y).descendant_side_pos (Q.descendant_side_pos hQp Y) c.2)))
  have hproj := retained_projection_test w₀ Q ρ m N σ J i a p t hap X Y hY
    (PlanarFalconer.policyDescriptorList A N q a t)
    (by rw [hp]; exact suffix_policy_projection_mem A htN hwide (by simpa only [← hp] using hapt))
    G (fun _ h => h) (fun x hx y hy => sub_ne_zero.mp (norm_pos_iff.mp (hg.trans_le (hpoints hx hy))))
  have hchild (c) (hc : c ∈ retainedCellPairs ρ ρ (Q.descendant X) (Q.descendant Y) (p-a) G) :
      ((Q.descendant X).descendant c.1).carrier ×ˢ ((Q.descendant Y).descendant c.2).carrier ⊆ H := by
    obtain ⟨hxlen,hylen⟩ := hlength c hc
    obtain ⟨_,x,hx,y,hy,hxy⟩ := Finset.mem_filter.mp hc
    have hsub := PlanarFalconer.policyDescriptorList_mono A (N := N) (q := q) (le_refl a) hpt
    have hboth := descriptorPairTests_mono w₀ Q ρ m N σ J i hsub hxy
    have hX' : (X++c.1).length = p := by simp only [List.length_append,hX,hxlen]; omega
    have hY' : (Y++c.2).length = p := by simp only [List.length_append,hY,hylen]; omega
    have hside : (Q.descendant (X++c.1)).side = 1/(2:ℝ)^p := by rw [Q.descendant_side,hX',hQ]
    have hh := h₂ N ((le_max_right _ _).trans hN) Q hQ ρ m
      (PlanarFalconer.policyDescriptorList A N q a p)
      (fun b hb => policy_descriptor_valid A hq (hpt.trans htN) hb)
      p (X++c.1) (Y++c.2) hX' hY'
      (fun b hb => (policy_descriptor_end_bounds A hq hb).1)
      g hg (by simpa only [Q.descendant_append] using hcenters c hc)
      (by rw [hside]; exact suffix_direction_small d hap)
      (fun b hb => by
        rw [hside]
        exact suffix_direction_buffer d hσ.le N hap
          (policy_descriptor_end_bounds A hq hb).2)
      i w₀ x y (by simpa only [Q.descendant_append] using hx)
      (by simpa only [Q.descendant_append] using hy) hboth
    simpa only [Q.descendant_append, H, policyTestPairs] using hh
  have hbound := tested_suffix_collision_bound ρ ρ (Q.descendant X) (Q.descendant Y)
    (p-a) G H (descriptorPairTests_measurable w₀ Q ρ m N σ J i _)
    (Q.descendant_side_pos hQp X) hPY hg (by positivity : 0 < 1/(2:ℝ)^t)
    (by rw [hsmallSide]; exact dyadic_side_mono hpt)
    (by rw [hsmallSide]; exact suffix_linearization_scale d (by omega))
    (by rw [hsmallSide]; exact h₁ N ((le_max_left _ _).trans hN) a p t (by omega) i hi)
    hcenters _ hproj hchild (100*((d:ℝ)+1))
  rw [hsmallSide] at hbound
  simp only [div_eq_mul_inv,one_mul] at hbound ⊢
  apply hbound.trans
  apply mul_le_mul' le_rfl
  apply measure_mono
  intro z hz
  change |z.1-z.2| ≤ _ at hz
  change |z.1-z.2| ≤ _
  apply hz.trans
  have hs := sqrt_dimension_le d
  have he : 1+4*Real.sqrt d ≤ 100*((d:ℝ)+1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  simpa only [mul_one,one_mul,div_eq_mul_inv] using
    mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1/(2:ℝ)^p)
theorem positiveCollisionCount_ne_top (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (m : ℝ → ℝ) (A : ℕ → ℝ)
    (N : ℕ) (σ : ℝ) (J i q a t : ℕ) (X Y : List (Fin d → Bool)) :
    positiveCollisionCount w₀ Q ρ m A N σ J i q a t X Y ≠ ⊤ := by
  unfold positiveCollisionCount
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
theorem positive_suffix_prefactor (N : ℕ) (M K : ℝ) {a p t : ℕ}
    (hap : a ≤ p) (hpt : p ≤ t) :
    ENNReal.ofReal ((2:ℝ)^(t-a)*((2:ℝ)^N)^(4*M)) *
        ENNReal.ofReal ((1/(2:ℝ)^(t-p))*((2:ℝ)^N)^K) =
      ENNReal.ofReal (((2:ℝ)^N)^K) *
        ENNReal.ofReal ((2:ℝ)^(p-a)*((2:ℝ)^N)^(4*M)) := by
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hp : (2:ℝ)^(t-a) = (2:ℝ)^(p-a)*(2:ℝ)^(t-p) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hp]
  field_simp
theorem uniform_policy_suffix_count {σ : ℝ} (hσ : 0 < σ)
    {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube d), Q.side = 1 →
      ∀ (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (m : ℝ → ℝ) (A : ℕ → ℝ)
        (q a p t i : ℕ), 0 < q → t ≤ N → a+100*q < t →
        p = PlanarFalconer.policyDepth A N q a t → a+t < 2*p → i ≤ J →
      ∀ (w₀ : Sphere d) (X Y : List (Fin d → Bool)), X.length = a → Y.length = a →
      125*((d:ℝ)+1)*(Q.descendant X).side ≤
        ‖(Q.descendant X).center-(Q.descendant Y).center‖ →
      positiveCollisionCount w₀ Q ρ m A N σ J i q a t X Y ≤
        (((PlanarFalconer.bandOffsets (100*((d:ℝ)+1))).card : ℝ≥0∞) *
          ((PlanarFalconer.bandOffsets 3).card : ℝ≥0∞) *
          ENNReal.ofReal (((2:ℝ)^N)^(
            Regularization.profileDrop m N ((d:ℝ)/2) p t+1000*((d:ℝ)+1)*σ))) *
        positiveCollisionCount w₀ Q ρ m A N σ J (i+1) q a p X Y := by
  obtain ⟨N₀,h₀⟩ := uniform_policy_suffix_collision (d := d) hσ hJ
  refine ⟨N₀,?_⟩
  intro N hN Q hQ ρ _ m A q a p t i hq htN hwide hp hapt hi w₀ X Y hX hY hsep
  have hc := h₀ N hN Q hQ ρ m A q a p t i hq htN hwide hp hapt hi w₀ X Y hX hY hsep
  have hpi := PlanarFalconer.policyDepth_interior A hq
    (PlanarFalconer.policyBlocks_nonempty hq htN hwide)
  rw [← hp] at hpi
  have hap : a ≤ p := by omega
  have hpt : p ≤ t := by omega
  unfold positiveCollisionCount
  apply (mul_le_mul' (le_refl (ENNReal.ofReal ((2:ℝ)^(t-a)*((2:ℝ)^N)^(4*m a)))) hc).trans_eq
  let K := Regularization.profileDrop m N ((d:ℝ)/2) p t+1000*((d:ℝ)+1)*σ
  let B : ℝ≥0∞ := ((PlanarFalconer.bandOffsets (100*((d:ℝ)+1))).card : ℝ≥0∞) *
    ((PlanarFalconer.bandOffsets 3).card : ℝ≥0∞)
  let C : ℝ≥0∞ := ((testedCellDistance ρ ρ (Q.descendant X) (Q.descendant Y)
    (policyTestPairs w₀ Q ρ m A N σ J (i+1) q a p)).prod
    (testedCellDistance ρ ρ (Q.descendant X) (Q.descendant Y)
    (policyTestPairs w₀ Q ρ m A N σ J (i+1) q a p)))
      {z : ℝ × ℝ | |z.1-z.2| ≤ (100*((d:ℝ)+1))/(2:ℝ)^p}
  change ENNReal.ofReal ((2:ℝ)^(t-a)*((2:ℝ)^N)^(4*m a)) *
      (B*ENNReal.ofReal ((1/(2:ℝ)^(t-p))*((2:ℝ)^N)^K)*C) =
    (B*ENNReal.ofReal (((2:ℝ)^N)^K)) *
      (ENNReal.ofReal ((2:ℝ)^(p-a)*((2:ℝ)^N)^(4*m a))*C)
  calc
    _ = B*(ENNReal.ofReal ((2:ℝ)^(t-a)*((2:ℝ)^N)^(4*m a)) *
        ENNReal.ofReal ((1/(2:ℝ)^(t-p))*((2:ℝ)^N)^K))*C := by ring
    _ = _ := by rw [positive_suffix_prefactor N (m a) K hap hpt]; ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d : ℕ}
theorem dyadic_distance_collision_fourier (d : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (a t : ℕ), a ≤ t →
      (2:ℝ)^(t-a) * (μ.prod μ).real
        {z : ℝ × ℝ | |z.1-z.2| ≤ 100*((d:ℝ)+1)/(2:ℝ)^t} ≤
      (C/(2:ℝ)^a) * ∫ r in Icc (-(2:ℝ)^t) ((2:ℝ)^t), ‖charFun μ r‖^2 := by
  obtain ⟨C,hC,h⟩ := PlanarFalconer.finite_measure_distance_collision_fourier
  refine ⟨((d:ℝ)+1)*C,by positivity,?_⟩
  intro μ _ a t hat
  let A := (2:ℝ)^t/((d:ℝ)+1)
  have hA : 0 < A := by dsimp [A]; positivity
  have hAle : A ≤ (2:ℝ)^t := by
    apply (div_le_iff₀ (by positivity : 0 < (d:ℝ)+1)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) d,show 0 ≤ (2:ℝ)^t by positivity]
  have htol : 100/A = 100*((d:ℝ)+1)/(2:ℝ)^t := by dsimp [A]; field_simp
  have hh := h μ A hA
  rw [htol] at hh
  have hi : IntegrableOn (fun r => ‖charFun μ r‖^2)
      (Icc (-(2:ℝ)^t) ((2:ℝ)^t)) := by
    simpa only [one_mul,IntegrableOn] using
      PlanarFalconer.charFun_sq_integrable_finite μ
        (volume.restrict (Icc (-(2:ℝ)^t) ((2:ℝ)^t))) 1
  have hsub : Icc (-A) A ⊆ Icc (-(2:ℝ)^t) ((2:ℝ)^t) := by
    intro r hr
    exact ⟨by linarith [hr.1],hr.2.trans hAle⟩
  have hint := integral_mono_measure (Measure.restrict_mono hsub le_rfl)
    (Filter.Eventually.of_forall (fun r => sq_nonneg ‖charFun μ r‖)) hi
  have hpow : (2:ℝ)^t = (2:ℝ)^a * (2:ℝ)^(t-a) := by
    rw [← pow_add,Nat.add_sub_of_le hat]
  have hscale : (2:ℝ)^(t-a) = (((d:ℝ)+1)/(2:ℝ)^a)*A := by
    dsimp [A]
    rw [hpow]
    field_simp
  calc
    _ = (((d:ℝ)+1)/(2:ℝ)^a) *
        (A*(μ.prod μ).real {z : ℝ × ℝ | |z.1-z.2| ≤ 100*((d:ℝ)+1)/(2:ℝ)^t}) := by
      rw [hscale]; ring
    _ ≤ (((d:ℝ)+1)/(2:ℝ)^a) *
        (C*∫ r in Icc (-A) A, ‖charFun μ r‖^2) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ (((d:ℝ)+1)/(2:ℝ)^a) *
        (C*∫ r in Icc (-(2:ℝ)^t) ((2:ℝ)^t), ‖charFun μ r‖^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint hC.le) (by positivity)
    _ = _ := by ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory Set Filter
open scoped Topology ENNReal
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
theorem filteredPushforward_mono (f : X → Y) (hf : Measurable f)
    (ρ : Measure X) {G H : Set X} (hGH : G ⊆ H) :
    filteredPushforward f ρ G ≤ filteredPushforward f ρ H :=
  Measure.map_mono (Measure.restrict_mono hGH le_rfl) hf
theorem filteredPushforward_mass (f : X → Y) (hf : Measurable f)
    (ρ : Measure X) (G : Set X) : filteredPushforward f ρ G univ = ρ G := by
  rw [filteredPushforward, Measure.map_apply hf MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ]
theorem antitone_filteredPushforward (f : X → Y) (hf : Measurable f)
    (ρ : Measure X) {G : ℕ → Set X} (hG : Antitone G) :
    Antitone (fun n => filteredPushforward f ρ (G n)) := by
  intro i j hij
  exact filteredPushforward_mono f hf ρ (hG hij)
theorem filteredPushforward_tail_mass_tendsto (f : X → Y) (hf : Measurable f)
    (ρ : Measure X) [IsFiniteMeasure ρ] (G : ℕ → Set X)
    (hG : ∀ n, MeasurableSet (G n)) (hmono : Antitone G) :
    Tendsto (fun n => (filteredPushforward f ρ (G n) -
      filteredPushforward f ρ (⋂ j, G j)).real univ) atTop (𝓝 0) := by
  have hle (n : ℕ) : filteredPushforward f ρ (⋂ j, G j) ≤
      filteredPushforward f ρ (G n) :=
    filteredPushforward_mono f hf ρ (iInter_subset G n)
  have hm := tendsto_measure_iInter_atTop (μ := ρ)
    (fun n => (hG n).nullMeasurableSet) hmono ⟨0, measure_ne_top ρ _⟩
  have hr := ((ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp hm).sub_const
    ((ρ (⋂ j, G j)).toReal)
  simp only [sub_self] at hr
  convert hr using 1
  funext n
  rw [Measure.real, Measure.sub_apply MeasurableSet.univ (hle n),
    ENNReal.toReal_sub_of_le (hle n univ) (measure_ne_top _ univ),
    filteredPushforward_mass f hf, filteredPushforward_mass f hf]
  rfl
theorem filteredPushforward_positive (f : X → Y) (hf : Measurable f)
    (ρ : Measure X) {G : Set X} (hG : 0 < ρ G) :
    0 < filteredPushforward f ρ G univ := by
  rwa [filteredPushforward_mass f hf]
theorem filteredPushforward_carried (f : X → Y) (hf : Measurable f)
    (ρ : Measure X) (G : Set X) {D : Set Y} (hD : MeasurableSet D)
    (hcarry : ρ (f ⁻¹' Dᶜ) = 0) : filteredPushforward f ρ G Dᶜ = 0 := by
  rw [filteredPushforward, Measure.map_apply hf hD.compl]
  exact le_antisymm ((Measure.restrict_apply_le G _).trans_eq hcarry) bot_le
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X : Type} [MeasurableSpace X]
theorem finite_withDensity_of_bounded (π : Measure X) [IsFiniteMeasure π]
    (w : X → ℝ≥0∞) {C : ℝ≥0∞} (hC : C < ∞) (hbound : ∀ᵐ x ∂π, w x ≤ C) :
    IsFiniteMeasure (π.withDensity w) := by
  constructor
  rw [withDensity_apply w MeasurableSet.univ,Measure.restrict_univ]
  apply lt_of_le_of_lt (lintegral_mono_ae hbound)
  rw [lintegral_const]
  exact ENNReal.mul_lt_top hC (measure_lt_top π univ)
theorem withDensity_positive_of_lower (π : Measure X) (w : X → ℝ≥0∞)
    {c : ℝ≥0∞} (hc : 0 < c) (hbound : ∀ᵐ x ∂π, c ≤ w x)
    (S : Set X) (hS : MeasurableSet S) (hpos : 0 < π S) :
    0 < π.withDensity w S := by
  rw [withDensity_apply w hS]
  have hlow : c * π S ≤ ∫⁻ x in S, w x ∂π := by
    rw [← Measure.restrict_apply_univ (μ := π) (s := S),← lintegral_const]
    exact lintegral_mono_ae (ae_restrict_of_ae hbound)
  exact (ENNReal.mul_pos hc.ne' hpos.ne').trans_le hlow
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem RegularizedProfileData.cell_mass_upper {Q : DyadicCube d}
    {ρ : Measure (Space d)} {N : ℕ} {s lam : ℝ} {m : ℝ → ℝ}
    (h : RegularizedProfileData Q ρ N s lam m)
    {a : ℕ} (ha : a ≤ N) (X : CellPath d) (hX : X.length = a) :
    (ρ (Q.descendant X).carrier).toReal ≤
      ((2:ℝ)^N)^(((d:ℝ)+1)*lam-m ((a:ℝ)/N)) := by
  by_cases hp : 0 < ρ (Q.descendant X).carrier
  · exact (h.cells a ha X hX hp).2.trans_eq
      (Real.rpow_add (by positivity) _ _).symm
  · have hz : ρ (Q.descendant X).carrier = 0 := le_antisymm (le_of_not_gt hp) bot_le
    rw [hz,ENNReal.toReal_zero]
    positivity
theorem RegularizedProfileData.descendant_count {Q : DyadicCube d}
    {ρ : Measure (Space d)} {N : ℕ} {s lam : ℝ} {m : ℝ → ℝ}
    (h : RegularizedProfileData Q ρ N s lam m)
    {a p : ℕ} (hap : a ≤ p) (hp : p ≤ N)
    (X : CellPath d) (hX : X.length = a) :
    (((Q.descendant X).occupiedPaths ρ (p-a)).card : ℝ) ≤
      ((2:ℝ)^N)^(m ((p:ℝ)/N)-m ((a:ℝ)/N)+2*((d:ℝ)+1)*lam) := by
  let := h.probability
  let R := (2:ℝ)^N
  let ℓ := ((d:ℝ)+1)*lam
  let lo := R^(-ℓ-m ((p:ℝ)/N))
  let S := (Q.descendant X).occupiedPaths ρ (p-a)
  have hlo : 0 < lo := by dsimp [lo,R]; positivity
  have hmass (z : CellPath d) (hz : z ∈ S) :
      lo ≤ (ρ ((Q.descendant X).descendant z).carrier).toReal := by
    have hz' : z ∈ cubePaths d (p-a) ∧
        0 < ρ ((Q.descendant X).descendant z).carrier := by
      simpa only [S,DyadicCube.occupiedPaths,Finset.mem_filter] using hz
    obtain ⟨hz,hpos⟩ := hz'
    have hlen : (X++z).length = p := by
      simp only [List.length_append,hX,(mem_cubePaths _ _ _).mp hz]
      omega
    have hh := (h.cells p hp (X++z) hlen
      (by simpa only [Q.descendant_append] using hpos)).1
    simpa only [Q.descendant_append,lo,R,ℓ,sub_eq_add_neg,neg_mul,
      Real.rpow_add (by positivity : 0 < (2:ℝ)^N)] using hh
  have he : ρ (Q.descendant X).carrier =
      ∑ z ∈ S, ρ ((Q.descendant X).descendant z).carrier := by
    have hh := congrArg (fun ν : Measure (Space d) => ν univ)
      ((Q.descendant X).restrict_occupiedPaths ρ (p-a))
    simpa only [Measure.restrict_apply_univ,Measure.finsetSum_apply,S] using hh
  have hr : (ρ (Q.descendant X).carrier).toReal =
      ∑ z ∈ S, (ρ ((Q.descendant X).descendant z).carrier).toReal := by
    rw [he,ENNReal.toReal_sum]
    intro z _
    exact measure_ne_top ρ _
  have hc : (S.card:ℝ)*lo ≤ R^(ℓ-m ((a:ℝ)/N)) := by
    calc
      _ = ∑ _z ∈ S, lo := by simp
      _ ≤ ∑ z ∈ S, (ρ ((Q.descendant X).descendant z).carrier).toReal :=
        Finset.sum_le_sum hmass
      _ = (ρ (Q.descendant X).carrier).toReal := hr.symm
      _ ≤ _ := h.cell_mass_upper (hap.trans hp) X hX
  apply (le_div_iff₀ hlo).mpr at hc
  apply hc.trans_eq
  dsimp only [lo,R,ℓ]
  rw [← Real.rpow_sub (by positivity)]
  congr 1
  ring
theorem RegularizedProfileData.pair_count {Q : DyadicCube d}
    {ρ : Measure (Space d)} {N : ℕ} {s lam : ℝ} {m : ℝ → ℝ}
    (h : RegularizedProfileData Q ρ N s lam m)
    {a p : ℕ} (hap : a ≤ p) (hp : p ≤ N)
    (X Y : CellPath d) (hX : X.length = a) (hY : Y.length = a) :
    ((((Q.descendant X).occupiedPaths ρ (p-a)) ×ˢ
      ((Q.descendant Y).occupiedPaths ρ (p-a))).card : ℝ) ≤
      ((2:ℝ)^N)^(2*(m ((p:ℝ)/N)-m ((a:ℝ)/N))+4*((d:ℝ)+1)*lam) := by
  rw [Finset.card_product,Nat.cast_mul]
  calc
    _ ≤ ((2:ℝ)^N)^(m ((p:ℝ)/N)-m ((a:ℝ)/N)+2*((d:ℝ)+1)*lam) *
        ((2:ℝ)^N)^(m ((p:ℝ)/N)-m ((a:ℝ)/N)+2*((d:ℝ)+1)*lam) :=
      mul_le_mul (h.descendant_count hap hp X hX) (h.descendant_count hap hp Y hY)
        (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
theorem RegularizedProfileData.pair_count_two {Q₁ Q₂ : DyadicCube d}
    {ρ₁ ρ₂ : Measure (Space d)} {N : ℕ} {s₁ s₂ lam : ℝ} {m₁ m₂ : ℝ → ℝ}
    (h₁ : RegularizedProfileData Q₁ ρ₁ N s₁ lam m₁)
    (h₂ : RegularizedProfileData Q₂ ρ₂ N s₂ lam m₂)
    {a p : ℕ} (hap : a ≤ p) (hp : p ≤ N)
    (X Y : CellPath d) (hX : X.length = a) (hY : Y.length = a) :
    ((((Q₁.descendant X).occupiedPaths ρ₁ (p-a)) ×ˢ
      ((Q₂.descendant Y).occupiedPaths ρ₂ (p-a))).card : ℝ) ≤
      ((2:ℝ)^N)^((m₁ ((p:ℝ)/N)-m₁ ((a:ℝ)/N))+
        (m₂ ((p:ℝ)/N)-m₂ ((a:ℝ)/N))+4*((d:ℝ)+1)*lam) := by
  rw [Finset.card_product,Nat.cast_mul]
  calc
    _ ≤ ((2:ℝ)^N)^(m₁ ((p:ℝ)/N)-m₁ ((a:ℝ)/N)+2*((d:ℝ)+1)*lam) *
        ((2:ℝ)^N)^(m₂ ((p:ℝ)/N)-m₂ ((a:ℝ)/N)+2*((d:ℝ)+1)*lam) :=
      mul_le_mul (h₁.descendant_count hap hp X hX) (h₂.descendant_count hap hp Y hY)
        (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
theorem complex_sum_square {ι : Type} (S : Finset ι) (F : ι → ℂ) :
    ((‖∑ i ∈ S, F i‖^2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, F i * star (F j) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm
theorem integral_cross_sum_norm {X ι : Type} [MeasurableSpace X]
    (μ : Measure X) (S : Finset ι) (F : ι → X → ℂ) :
    ‖∫ x, ∑ i ∈ S, ∑ j ∈ S, F i x * star (F j x) ∂μ‖ =
      ∫ x, ‖∑ i ∈ S, F i x‖^2 ∂μ := by
  have he : (∫ x, ∑ i ∈ S, ∑ j ∈ S, F i x * star (F j x) ∂μ) =
      ((∫ x, ‖∑ i ∈ S, F i x‖^2 ∂μ : ℝ) : ℂ) := by
    simp_rw [← complex_sum_square]
    exact integral_ofReal
  rw [he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
theorem dyadicPairTransform_sum {d : ℕ} (Q₁ Q₂ : DyadicCube d)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (n : ℕ) (Ma₁ Ma₂ Mp₁ Mp₂ : ℝ) (hMp₁ : Mp₁ ≠ 0) (hMp₂ : Mp₂ ≠ 0)
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C : ℝ} (hbB : ∀ x w, ‖b x w‖ ≤ B) (hcC : ∀ x w, ‖c x w‖ ≤ C)
    (z : ℝ × (Sphere d × Sphere d)) :
    endpointTransform (μ.restrict Q₁.carrier) Ma₁ b z.1 z.2.1 *
      endpointTransform (ν.restrict Q₂.carrier) Ma₂ c z.1 z.2.2 =
    ((Mp₁ / Ma₁) * (Mp₂ / Ma₂)) •
      ∑ p ∈ Q₁.occupiedPaths μ n ×ˢ Q₂.occupiedPaths ν n,
        dyadicPairTransform Q₁ Q₂ μ ν Mp₁ Mp₂ b c p z := by
  rw [Q₁.endpointTransform_split μ n Ma₁ Mp₁ hMp₁ b hb hbB,
    Q₂.endpointTransform_split ν n Ma₂ Mp₂ hMp₂ c hc hcC,
    smul_mul_smul_comm, Finset.sum_product]
  congr 1
  simp only [dyadicPairTransform, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm
theorem independentAngularEnergy_dyadic_expansion {d : ℕ} (Q₁ Q₂ : DyadicCube d)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (n : ℕ) (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (Ma₁ Ma₂ Mp₁ Mp₂ : ℝ) (hMa₁ : 0 < Ma₁) (hMa₂ : 0 < Ma₂)
    (hMp₁ : Mp₁ ≠ 0) (hMp₂ : Mp₂ ≠ 0)
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hbB : ∀ x w, ‖b x w‖ ≤ B) (hcC : ∀ x w, ‖c x w‖ ≤ C) :
    independentAngularEnergy a v Ψ
      (fun z => endpointTransform (μ.restrict Q₁.carrier) Ma₁ b z.1 z.2)
      (fun z => endpointTransform (ν.restrict Q₂.carrier) Ma₂ c z.1 z.2) =
    (2 : ℝ)^((d : ℝ)*(v-a)) * ((Mp₁/Ma₁)*(Mp₂/Ma₂))^2 *
      ‖∫ z, ∑ row ∈ Q₁.occupiedPaths μ n ×ˢ Q₂.occupiedPaths ν n,
        ∑ col ∈ Q₁.occupiedPaths μ n ×ˢ Q₂.occupiedPaths ν n,
          dyadicPairTransform Q₁ Q₂ μ ν Mp₁ Mp₂ b c row z *
            star (dyadicPairTransform Q₁ Q₂ μ ν Mp₁ Mp₂ b c col z)
        ∂angularProductMeasure d v Ψ‖ := by
  rw [independentAngularEnergy_product_integral a v Ψ _ _
    (measurable_endpointTransform _ _ b hb) (measurable_endpointTransform _ _ c hc)
    (show 0 ≤ B * (μ.restrict Q₁.carrier).real Set.univ / Ma₁ by positivity)
    (show 0 ≤ C * (ν.restrict Q₂.carrier).real Set.univ / Ma₂ by positivity)
    (fun z => endpointTransform_norm_le _ hMa₁ b hbB z.1 z.2)
    (fun z => endpointTransform_norm_le _ hMa₂ c hcC z.1 z.2)]
  simp_rw [dyadicPairTransform_sum Q₁ Q₂ μ ν n Ma₁ Ma₂ Mp₁ Mp₂ hMp₁ hMp₂ b c hb hc hbB hcC,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [integral_const_mul, integral_cross_sum_norm]
  ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
theorem DyadicCube.neighbor_card {d n L : ℕ} (Q : DyadicCube d)
    (hQ : 0 < Q.side) (A : Finset (List (Fin d → Bool)))
    (hA : ∀ p ∈ A, p.length = n) (a : List (Fin d → Bool)) (ha : a.length = n)
    {τ : ℝ} (hL : τ*((2:ℝ)^n/Q.side) ≤ L) :
    (A.filter (fun p => ‖(Q.descendant p).center-(Q.descendant a).center‖ ≤ τ)).card ≤
      (2*L+1)^d := by
  classical
  let T := A.filter (fun p => ‖(Q.descendant p).center-(Q.descendant a).center‖ ≤ τ)
  have hinj : Set.InjOn dyadicCode (↑T : Set (List (Fin d → Bool))) := by
    intro p hp q hq he
    exact dyadicCode_injective_at_depth (hA p (Finset.mem_filter.mp hp).1)
      (hA q (Finset.mem_filter.mp hq).1) he
  rw [← Finset.card_image_of_injOn hinj]
  apply grid_ball_card (show 0 < (2:ℝ)^n/Q.side by positivity) hL _ (dyadicCode a)
  intro z hz
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hp,hnear⟩ := Finset.mem_filter.mp hp
  rwa [← Q.center_sub_eq_grid_sub p a (hA p hp) ha]
theorem nearDyadicEdge_symm {d : ℕ} (Q₁ Q₂ : DyadicCube d) (τ : ℝ)
    (row col : List (Fin d → Bool) × List (Fin d → Bool)) :
    nearDyadicEdge Q₁ Q₂ τ row col ↔ nearDyadicEdge Q₁ Q₂ τ col row := by
  simp only [nearDyadicEdge,norm_sub_rev]
theorem nearDyadic_degree {d n L : ℕ} (Q₁ Q₂ : DyadicCube d)
    (hQ₁ : 0 < Q₁.side) (hQ₂ : 0 < Q₂.side)
    (A B : Finset (List (Fin d → Bool)))
    (hA : ∀ p ∈ A, p.length = n) (hB : ∀ p ∈ B, p.length = n)
    {τ : ℝ} (hL₁ : τ*((2:ℝ)^n/Q₁.side) ≤ L)
    (hL₂ : τ*((2:ℝ)^n/Q₂.side) ≤ L)
    (row : List (Fin d → Bool) × List (Fin d → Bool)) (hr : row ∈ A ×ˢ B) :
    ((A ×ˢ B).filter (nearDyadicEdge Q₁ Q₂ τ row)).card ≤ (2*L+1)^(2*d) := by
  have heq : (A ×ˢ B).filter (nearDyadicEdge Q₁ Q₂ τ row) =
      (A.filter (fun p => ‖(Q₁.descendant p).center-(Q₁.descendant row.1).center‖ ≤ τ)) ×ˢ
      (B.filter (fun p => ‖(Q₂.descendant p).center-(Q₂.descendant row.2).center‖ ≤ τ)) := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_product,nearDyadicEdge]
    tauto
  rw [heq,Finset.card_product]
  calc
    _ ≤ (2*L+1)^d*(2*L+1)^d := Nat.mul_le_mul
      (Q₁.neighbor_card hQ₁ A hA row.1 (hA _ (Finset.mem_product.mp hr).1) hL₁)
      (Q₂.neighbor_card hQ₂ B hB row.2 (hB _ (Finset.mem_product.mp hr).2) hL₂)
    _ = _ := by rw [← pow_add]; congr 1; omega
theorem dyadic_near_energy_bound {d n L : ℕ} (Q₁ Q₂ : DyadicCube d)
    (hQ₁ : 0 < Q₁.side) (hQ₂ : 0 < Q₂.side)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hbB : ∀ x w, ‖b x w‖ ≤ B) (hcC : ∀ x w, ‖c x w‖ ≤ C)
    {τ : ℝ} (hL₁ : τ*((2:ℝ)^n/Q₁.side) ≤ L)
    (hL₂ : τ*((2:ℝ)^n/Q₂.side) ≤ L)
    (a p v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)] :
    (2:ℝ)^((d:ℝ)*(v-a)) *
      ‖∫ z, ∑ row ∈ Q₁.occupiedPaths μ n ×ˢ Q₂.occupiedPaths ν n,
        ∑ col ∈ Q₁.occupiedPaths μ n ×ˢ Q₂.occupiedPaths ν n,
          if nearDyadicEdge Q₁ Q₂ τ row col then
            dyadicPairTransform Q₁ Q₂ μ ν M₁ M₂ b c row z *
              star (dyadicPairTransform Q₁ Q₂ μ ν M₁ M₂ b c col z) else 0
        ∂angularProductMeasure d v Ψ‖ ≤
    (2:ℝ)^((d:ℝ)*(p-a)) * ((2*L+1)^(2*d):ℕ) *
      ∑ row ∈ Q₁.occupiedPaths μ n ×ˢ Q₂.occupiedPaths ν n,
        independentAngularEnergy p v Ψ
          (fun z => endpointTransform (μ.restrict (Q₁.descendant row.1).carrier) M₁ b z.1 z.2)
          (fun z => endpointTransform (ν.restrict (Q₂.descendant row.2).carrier) M₂ c z.1 z.2) := by
  let S := Q₁.occupiedPaths μ n ×ˢ Q₂.occupiedPaths ν n
  let U := fun row : List (Fin d → Bool) × List (Fin d → Bool) => fun z : ℝ × Sphere d =>
    endpointTransform (μ.restrict (Q₁.descendant row.1).carrier) M₁ b z.1 z.2
  let V := fun row : List (Fin d → Bool) × List (Fin d → Bool) => fun z : ℝ × Sphere d =>
    endpointTransform (ν.restrict (Q₂.descendant row.2).carrier) M₂ c z.1 z.2
  let bound₁ := fun row : List (Fin d → Bool) × List (Fin d → Bool) =>
    B*(μ.restrict (Q₁.descendant row.1).carrier).real Set.univ/M₁
  let bound₂ := fun row : List (Fin d → Bool) × List (Fin d → Bool) =>
    C*(ν.restrict (Q₂.descendant row.2).carrier).real Set.univ/M₂
  have hdg (row : List (Fin d → Bool) × List (Fin d → Bool)) (hr : row ∈ S) :
      (S.filter (nearDyadicEdge Q₁ Q₂ τ row)).card ≤ (2*L+1)^(2*d) :=
    nearDyadic_degree Q₁ Q₂ hQ₁ hQ₂ _ _
      (fun q hq => (mem_cubePaths d n q).mp (Finset.mem_filter.mp hq).1)
      (fun q hq => (mem_cubePaths d n q).mp (Finset.mem_filter.mp hq).1) hL₁ hL₂ row hr
  have hcol (col : List (Fin d → Bool) × List (Fin d → Bool)) (hc : col ∈ S) :
      (S.filter (fun row => nearDyadicEdge Q₁ Q₂ τ row col)).card ≤ (2*L+1)^(2*d) := by
    simpa only [nearDyadicEdge_symm Q₁ Q₂ τ _ col] using hdg col hc
  have hs := independentAngularEnergy_graph_schur p v Ψ S ({()} : Finset Unit)
    (fun _ => nearDyadicEdge Q₁ Q₂ τ) U V
    (fun _ _ => measurable_endpointTransform _ _ _ hb)
    (fun _ _ => measurable_endpointTransform _ _ _ hc)
    bound₁ bound₂ (fun _ _ => by dsimp [bound₁]; positivity)
    (fun _ _ => by dsimp [bound₂]; positivity)
    (fun _ _ z => endpointTransform_norm_le _ hM₁ b hbB z.1 z.2)
    (fun _ _ z => endpointTransform_norm_le _ hM₂ c hcC z.1 z.2)
    (fun _ _ => 1) ((2*L+1)^(2*d):ℕ)
    (by intros; norm_num) (by intros; simp)
    (fun _ _ row hr => by exact_mod_cast hdg row hr)
    (fun _ _ col hc => by exact_mod_cast hcol col hc)
  simp only [Finset.sum_singleton,one_smul] at hs
  have hexp : (2:ℝ)^((d:ℝ)*(v-a)) =
      (2:ℝ)^((d:ℝ)*(p-a))*(2:ℝ)^((d:ℝ)*(v-p)) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  rw [hexp]
  simpa only [mul_assoc,S,U,V,dyadicPairTransform,angularProductMeasure] using
    mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (by norm_num) ((d:ℝ)*(p-a)))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d : ℕ}
theorem profile_near_prefactor {N : ℕ} (hN : 0 < N)
    (d : ℕ) (m : ℝ → ℝ) (a p : ℕ) (lam : ℝ) :
    (profileModelMass m N p/profileModelMass m N a)^4 *
      (2:ℝ)^((d:ℝ)*((p:ℝ)-a)) *
      ((2:ℝ)^N)^(2*(m ((p:ℝ)/N)-m ((a:ℝ)/N))+4*((d:ℝ)+1)*lam) =
    ((2:ℝ)^N)^(-2*((m ((p:ℝ)/N)-((d:ℝ)/2)*(p:ℝ)/N)-
      (m ((a:ℝ)/N)-((d:ℝ)/2)*(a:ℝ)/N))+4*((d:ℝ)+1)*lam) := by
  have hR : 0 < (2:ℝ)^N := by positivity
  have hr : (profileModelMass m N p/profileModelMass m N a)^4 =
      ((2:ℝ)^N)^(-4*(m ((p:ℝ)/N)-m ((a:ℝ)/N))) := by
    unfold profileModelMass
    rw [← Real.rpow_sub hR,← Real.rpow_natCast,← Real.rpow_mul hR.le]
    congr 1
    ring
  rw [hr,← dyadic_rpow_change_base hN ((d:ℝ)*((p:ℝ)-a)),
    ← Real.rpow_add hR,← Real.rpow_add hR]
  congr 1
  ring
theorem profile_near_reduction (Q : DyadicCube d) (hQ : Q.side = 1)
    (ρ : Measure (Space d)) {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam m) (hN : 0 < N)
    {a p : ℕ} (hap : a ≤ p) (hp : p ≤ N)
    (X Y : List (Fin d → Bool)) (hX : X.length = a) (hY : Y.length = a)
    (v : ℝ) (Ψ : ℝ → ℝ) [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C E : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hbB : ∀ x w, ‖b x w‖ ≤ B) (hcC : ∀ x w, ‖c x w‖ ≤ C)
    (hchild : ∀ row ∈ (Q.descendant X).occupiedPaths ρ (p-a) ×ˢ
        (Q.descendant Y).occupiedPaths ρ (p-a),
      independentAngularEnergy p v Ψ
        (fun z => endpointTransform
          (ρ.restrict ((Q.descendant X).descendant row.1).carrier)
          (profileModelMass m N p) b z.1 z.2)
        (fun z => endpointTransform
          (ρ.restrict ((Q.descendant Y).descendant row.2).carrier)
          (profileModelMass m N p) c z.1 z.2) ≤ E) :
    profileNearEnergy (Q.descendant X) (Q.descendant Y) ρ m N a p v Ψ b c ≤
      ((2*(10*(d+1))+1)^(2*d):ℕ) *
      ((2:ℝ)^N)^(-2*((m ((p:ℝ)/N)-((d:ℝ)/2)*(p:ℝ)/N)-
        (m ((a:ℝ)/N)-((d:ℝ)/2)*(a:ℝ)/N))+4*((d:ℝ)+1)*lam)*E := by
  let := hreg.probability
  have hQpos : 0 < Q.side := by rw [hQ]; norm_num
  have hside (Z : List (Fin d → Bool)) (hZ : Z.length = a) :
      (Q.descendant Z).side = 1/(2:ℝ)^a := by rw [Q.descendant_side,hZ,hQ]
  have hgeom (Z : List (Fin d → Bool)) (hZ : Z.length = a) :
      (10*((d:ℝ)+1)/(2:ℝ)^p)*((2:ℝ)^(p-a)/(Q.descendant Z).side) ≤
        (10*(d+1):ℕ) := by
    have he : (2:ℝ)^a*(2:ℝ)^(p-a) = (2:ℝ)^p := by
      rw [← pow_add,Nat.add_sub_of_le hap]
    rw [hside Z hZ]
    push_cast
    apply le_of_eq
    calc
      _ = 10*((d:ℝ)+1)*((2:ℝ)^a*(2:ℝ)^(p-a))/(2:ℝ)^p := by
        field_simp
      _ = _ := by rw [he]; field_simp
  have hM : 0 < profileModelMass m N p := by unfold profileModelMass; positivity
  have hn := dyadic_near_energy_bound (Q.descendant X) (Q.descendant Y)
    (Q.descendant_side_pos hQpos X) (Q.descendant_side_pos hQpos Y)
    ρ ρ (profileModelMass m N p) (profileModelMass m N p) hM hM b c hb hc
    hB hC hbB hcC (hgeom X hX) (hgeom Y hY) a p v Ψ
  have hs := Finset.sum_le_sum hchild
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  have hrows := hreg.pair_count hap hp X Y hX hY
  have hsum := hs.trans (mul_le_mul_of_nonneg_right hrows hE)
  unfold profileNearEnergy
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left hn (by positivity)).trans
  calc
    _ = ((profileModelMass m N p/profileModelMass m N a)^4 *
        (2:ℝ)^((d:ℝ)*((p:ℝ)-a)) * ((2*(10*(d+1))+1)^(2*d):ℕ)) *
        ∑ row ∈ (Q.descendant X).occupiedPaths ρ (p-a) ×ˢ
          (Q.descendant Y).occupiedPaths ρ (p-a),
          independentAngularEnergy p v Ψ
            (fun z => endpointTransform
              (ρ.restrict ((Q.descendant X).descendant row.1).carrier)
              (profileModelMass m N p) b z.1 z.2)
            (fun z => endpointTransform
              (ρ.restrict ((Q.descendant Y).descendant row.2).carrier)
              (profileModelMass m N p) c z.1 z.2) := by ring
    _ ≤ ((profileModelMass m N p/profileModelMass m N a)^4 *
        (2:ℝ)^((d:ℝ)*((p:ℝ)-a)) * ((2*(10*(d+1))+1)^(2*d):ℕ)) *
        (((2:ℝ)^N)^(2*(m ((p:ℝ)/N)-m ((a:ℝ)/N))+4*((d:ℝ)+1)*lam)*E) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((2*(10*(d+1))+1)^(2*d):ℕ) *
        ((profileModelMass m N p/profileModelMass m N a)^4 *
          (2:ℝ)^((d:ℝ)*((p:ℝ)-a)) *
          ((2:ℝ)^N)^(2*(m ((p:ℝ)/N)-m ((a:ℝ)/N))+4*((d:ℝ)+1)*lam))*E := by ring
    _ = _ := by rw [profile_near_prefactor hN]
theorem profile_angular_terminal (Q : DyadicCube d) (ρ : Measure (Space d))
    {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam m) (hN : 0 < N)
    {a q : ℕ} (ha : a ≤ N) (X Y : List (Fin d → Bool))
    (hX : X.length = a) (hY : Y.length = a) (v : ℝ)
    (hv : v ≤ (a:ℝ)+100*q) (Ψ : ℝ → ℝ) {W B : ℝ}
    (hW : 0 ≤ W) (hΨ : ∀ t, Ψ t ≤ W) (hsupp : ∀ t, 4 < t → Ψ t = 0)
    (hB : 0 ≤ B) (b c : Space d → Sphere d → ℂ)
    (hb : ∀ x w, ‖b x w‖ ≤ B) (hc : ∀ x w, ‖c x w‖ ≤ B) :
    independentAngularEnergy a v Ψ
      (fun z => endpointTransform (ρ.restrict (Q.descendant X).carrier)
        (profileModelMass m N a) b z.1 z.2)
      (fun z => endpointTransform (ρ.restrict (Q.descendant Y).carrier)
        (profileModelMass m N a) c z.1 z.2) ≤
    (4*W*B^4*(sphereMeasure d).real univ^2) *
      ((2:ℝ)^N)^(100*(d:ℝ)*q/N+4*((d:ℝ)+1)*lam) := by
  let := hreg.probability
  have hR : 0 < (2:ℝ)^N := by positivity
  have hM : 0 < profileModelMass m N a := by unfold profileModelMass; positivity
  have hm (Z : List (Fin d → Bool)) (hZ : Z.length = a) :
      (ρ.restrict (Q.descendant Z).carrier).real univ/profileModelMass m N a ≤
        ((2:ℝ)^N)^(((d:ℝ)+1)*lam) := by
    rw [measureReal_def,Measure.restrict_apply_univ]
    apply (div_le_iff₀ hM).mpr
    exact (hreg.cell_mass_upper ha Z hZ).trans_eq
      (by rw [profileModelMass,← Real.rpow_add hR]; rfl)
  have h := endpoint_angular_terminal (a:ℝ) v Ψ hW hΨ hsupp hB hR
    (ρ.restrict (Q.descendant X).carrier) (ρ.restrict (Q.descendant Y).carrier)
    (profileModelMass m N a) (profileModelMass m N a) hM hM
    (hm X hX) (hm Y hY) b c hb hc
  have hwidth : (2:ℝ)^((d:ℝ)*(v-a)) ≤
      ((2:ℝ)^N)^(100*(d:ℝ)*q/N) := by
    rw [dyadic_rpow_change_base hN]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  apply h.trans
  calc
    _ ≤ (4*W*B^4*(sphereMeasure d).real univ^2) *
        ((2:ℝ)^N)^(100*(d:ℝ)*q/N) * ((2:ℝ)^N)^(4*(((d:ℝ)+1)*lam)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwidth (by positivity))
        (by positivity)
    _ = _ := by rw [mul_assoc,← Real.rpow_add hR]; congr 2; ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem restrict_smul_le_withDensity {X : Type} [MeasurableSpace X]
    (μ : Measure X) (G : Set X) (hG : MeasurableSet G)
    (w : X → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ᵐ x ∂μ, x ∈ G → c ≤ w x) :
    c • μ.restrict G ≤ μ.withDensity w := by
  rw [← withDensity_const,← withDensity_indicator hG]
  apply withDensity_mono
  filter_upwards [h] with x hx
  by_cases hxG : x ∈ G
  · simpa only [indicator_of_mem hxG] using hx hxG
  · simp only [indicator_of_notMem hxG]
    exact bot_le
theorem dyadic_collision_fourier_of_domination (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (c : ℝ), 0 ≤ c → ENNReal.ofReal c • μ ≤ ν →
      ∀ (a t : ℕ), a ≤ t →
      c^2 * (2:ℝ)^(t-a) * (μ.prod μ).real
        {z : ℝ × ℝ | |z.1-z.2| ≤ 100*((d:ℝ)+1)/(2:ℝ)^t} ≤
      (C/(2:ℝ)^a) * ∫ r in Icc (-(2:ℝ)^t) ((2:ℝ)^t), ‖charFun ν r‖^2 := by
  obtain ⟨C,hC,hb⟩ := dyadic_distance_collision_fourier d
  refine ⟨C,hC,?_⟩
  intro μ ν _ _ c hc hdom a t hat
  have hp := Measure.prod_mono hdom hdom
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    ← ENNReal.ofReal_mul hc] at hp
  have hr := ENNReal.toReal_mono (measure_ne_top (ν.prod ν) _)
    (hp {z : ℝ × ℝ | |z.1-z.2| ≤ 100*((d:ℝ)+1)/(2:ℝ)^t})
  simp only [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg hc hc)] at hr
  have hh := (mul_le_mul_of_nonneg_left hr (show 0 ≤ (2:ℝ)^(t-a) by positivity)).trans
    (hb ν a t hat)
  simpa only [measureReal_def,pow_two,mul_assoc,mul_left_comm,mul_comm] using hh
theorem descriptorPairWeight_measurable (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i a : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)) :
    Measurable (descriptorPairWeight w₀ Q ρ m N σ J i a B S) := by
  have hw := (normalizeToSphere_measurable w₀).comp (measurable_fst.sub measurable_snd)
  exact ((measurable_fst.dist measurable_snd).mul_const _).pow_const _ |>.mul
    ((descriptorProduct_measurable Q ρ (fun u => m (u/N)) N σ J i B S).comp (measurable_fst.prodMk hw)) |>.mul
    ((descriptorProduct_measurable Q ρ (fun u => m (u/N)) N σ J i B S).comp (measurable_snd.prodMk hw))
theorem maskedCellDistance_dominates
    (w₀ : Sphere d) (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i a : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d))
    (X Y : DyadicCube d) (G : Set (Space d × Space d)) (hG : MeasurableSet G)
    (c : ℝ) (_hc : 0 ≤ c)
    (hcore : ∀ᵐ z ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier), z ∈ G →
      descriptorProduct Q ρ (fun u => m (u/N)) N σ J i B S z.1 (normalizeToSphere w₀ (z.1-z.2)) = 1 ∧
      descriptorProduct Q ρ (fun u => m (u/N)) N σ J i B S z.2 (normalizeToSphere w₀ (z.1-z.2)) = 1)
    (hweight : ∀ᵐ z ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier), z ∈ G →
      c ≤ (dist z.1 z.2*(2:ℝ)^a)^(-(((d:ℝ)-1)/2))) :
    ENNReal.ofReal ((profileModelMass m N a)⁻¹^2*c) • testedCellDistance ρ ρ X Y G ≤
      maskedCellDistance w₀ Q ρ m N σ J i a B S X Y := by
  have hh := restrict_smul_le_withDensity ((ρ.restrict X.carrier).prod (ρ.restrict Y.carrier))
    G hG (fun z => ENNReal.ofReal ((profileModelMass m N a)⁻¹^2 *
      descriptorPairWeight w₀ Q ρ m N σ J i a B S z))
    (ENNReal.ofReal ((profileModelMass m N a)⁻¹^2*c)) (by
      filter_upwards [hcore,hweight] with z hz hw
      intro hzg
      obtain ⟨h₁,h₂⟩ := hz hzg
      apply ENNReal.ofReal_le_ofReal
      simpa only [descriptorPairWeight,h₁,h₂,mul_one] using
        mul_le_mul_of_nonneg_left (hw hzg) (sq_nonneg _))
  have hm := Measure.map_mono hh (show Measurable (fun z : Space d × Space d => dist z.1 z.2) by fun_prop)
  rw [Measure.map_smul] at hm
  simpa only [testedCellDistance,testedCellPair,maskedCellDistance] using hm
theorem profileModelMass_inverse_four (m : ℝ → ℝ) (N a : ℕ) :
    ((profileModelMass m N a)⁻¹)^4 = ((2:ℝ)^N)^(4*m ((a:ℝ)/N)) := by
  unfold profileModelMass
  rw [← Real.rpow_neg (by positivity : 0 ≤ (2:ℝ)^N),← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity : 0 ≤ (2:ℝ)^N)]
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
variable {d : ℕ}
theorem testedCellDistance_mass_le (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (P Q : DyadicCube d) (G : Set (Space d × Space d)) :
    testedCellDistance ρ ρ P Q G univ ≤ ρ P.carrier * ρ Q.carrier := by
  exact (testedCellDistance_le ρ ρ P Q G univ).trans_eq (cellDistance_mass ρ ρ P Q)
theorem positiveCollisionCount_mass_bound (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (m : ℝ → ℝ) (A : ℕ → ℝ)
    (N : ℕ) (σ : ℝ) (J i q a t : ℕ) (X Y : List (Fin d → Bool))
    (ℓ : ℝ)
    (hX : ρ (Q.descendant X).carrier ≤ ENNReal.ofReal (((2:ℝ)^N)^(ℓ-m a)))
    (hY : ρ (Q.descendant Y).carrier ≤ ENNReal.ofReal (((2:ℝ)^N)^(ℓ-m a))) :
    positiveCollisionCount w₀ Q ρ m A N σ J i q a t X Y ≤
      ENNReal.ofReal ((2:ℝ)^(t-a)*((2:ℝ)^N)^(4*ℓ)) := by
  let θ := testedCellDistance ρ ρ (Q.descendant X) (Q.descendant Y)
    (policyTestPairs w₀ Q ρ m A N σ J i q a t)
  have ht : θ univ ≤ (ENNReal.ofReal (((2:ℝ)^N)^(ℓ-m a)))^2 := by
    exact (testedCellDistance_mass_le ρ _ _ _).trans
      (by simpa only [pow_two] using mul_le_mul' hX hY)
  have hc : (θ.prod θ) {z : ℝ × ℝ | |z.1-z.2| ≤ 100*((d:ℝ)+1)/(2:ℝ)^t} ≤
      (ENNReal.ofReal (((2:ℝ)^N)^(ℓ-m a)))^4 := by
    calc
      _ ≤ (θ.prod θ) univ := measure_mono (subset_univ _)
      _ = θ univ * θ univ := by rw [← univ_prod_univ,Measure.prod_prod]
      _ ≤ _ := by convert mul_le_mul' ht ht using 1 <;> (first | rfl | ring)
  change ENNReal.ofReal ((2:ℝ)^(t-a)*((2:ℝ)^N)^(4*m a)) * (θ.prod θ) _ ≤ _
  apply (mul_le_mul' le_rfl hc).trans_eq
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hp : ((((2:ℝ)^N)^(ℓ-m a))^4) = ((2:ℝ)^N)^(4*(ℓ-m a)) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [hp,mul_assoc,← Real.rpow_add (by positivity)]
  congr 2
  ring
theorem positiveCollisionCount_regularized (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam m)
    (A : ℕ → ℝ) (σ : ℝ) (J i q : ℕ) {a t : ℕ}
    (ha : a ≤ N) (X Y : List (Fin d → Bool))
    (hX : X.length = a) (hY : Y.length = a) :
    positiveCollisionCount w₀ Q ρ (fun u => m (u/N)) A N σ J i q a t X Y ≤
      ENNReal.ofReal ((2:ℝ)^(t-a)*((2:ℝ)^N)^(4*((d:ℝ)+1)*lam)) := by
  let := hreg.probability
  have hcell (P : List (Fin d → Bool)) (hP : P.length = a) :
      ρ (Q.descendant P).carrier ≤
        ENNReal.ofReal (((2:ℝ)^N)^(((d:ℝ)+1)*lam-m ((a:ℝ)/N))) := by
    by_cases hp : 0 < ρ (Q.descendant P).carrier
    · rw [← ENNReal.ofReal_toReal (measure_ne_top ρ _)]
      apply ENNReal.ofReal_le_ofReal
      exact (hreg.cells a ha P hP hp).2.trans_eq
        (Real.rpow_add (by positivity) _ _).symm
    · simp only [not_lt,le_zero_iff] at hp
      rw [hp]
      exact zero_le
  simpa only [mul_assoc] using positiveCollisionCount_mass_bound w₀ Q ρ
    (fun u => m (u/N)) A N σ J i q a t X Y (((d:ℝ)+1)*lam)
    (hcell X hX) (hcell Y hY)
theorem positiveCollisionCount_terminal (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam m)
    (hN : 0 < N) (A : ℕ → ℝ) (σ : ℝ) (J i q : ℕ) {a t : ℕ}
    (ha : a ≤ N) (hat : a ≤ t) (ht : t ≤ a+100*q)
    (X Y : List (Fin d → Bool)) (hX : X.length = a) (hY : Y.length = a) :
    positiveCollisionCount w₀ Q ρ (fun u => m (u/N)) A N σ J i q a t X Y ≤
      ENNReal.ofReal (((2:ℝ)^N)^(100*(q:ℝ)/N+4*((d:ℝ)+1)*lam)) := by
  let := hreg.probability
  apply (positiveCollisionCount_regularized w₀ Q ρ hreg A σ J i q ha X Y hX hY).trans
  apply ENNReal.ofReal_le_ofReal
  have hwidth : (2:ℝ)^(t-a) ≤ ((2:ℝ)^N)^(100*(q:ℝ)/N) := by
    calc
      _ ≤ (2:ℝ)^(100*q) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = _ := by
        rw [dyadic_rpow_change_base hN]
        have he : (100*(q:ℝ)) = ((100*q:ℕ):ℝ) := by push_cast; ring
        rw [he,Real.rpow_natCast]
  calc
    _ ≤ ((2:ℝ)^N)^(100*(q:ℝ)/N)*((2:ℝ)^N)^(4*((d:ℝ)+1)*lam) :=
      mul_le_mul_of_nonneg_right hwidth (by positivity)
    _ = _ := (Real.rpow_add (by positivity) _ _).symm
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
 theorem descriptorPairWeight_bounds (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i a : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d))
    (hcover : ∀ b ∈ B, ∀ w : Sphere d,
      ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2)
    (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) (z : Space d × Space d)
    (hz : L ≤ dist z.1 z.2*(2:ℝ)^a) :
    0 ≤ descriptorPairWeight w₀ Q ρ m N σ J i a B S z ∧
      descriptorPairWeight w₀ Q ρ m N σ J i a B S z ≤ L^(-(((d:ℝ)-1)/2)) := by
  have h₁ := descriptorProduct_bounds Q ρ (fun u => m (u/N)) N σ J i B S hcover
    z.1 (normalizeToSphere w₀ (z.1-z.2))
  have h₂ := descriptorProduct_bounds Q ρ (fun u => m (u/N)) N σ J i B S hcover
    z.2 (normalizeToSphere w₀ (z.1-z.2))
  have hd' : (1:ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hh : -(((d:ℝ)-1)/2) ≤ 0 := by linarith
  have hr : 0 ≤ (dist z.1 z.2*(2:ℝ)^a)^(-(((d:ℝ)-1)/2)) :=
    (Real.rpow_pos_of_pos (hL.trans_le hz) _).le
  constructor
  · exact mul_nonneg (mul_nonneg hr h₁.1) h₂.1
  · apply (mul_le_of_le_one_right (mul_nonneg hr h₁.1) h₂.2).trans
    exact (mul_le_of_le_one_right hr h₁.2).trans (Real.rpow_le_rpow_of_nonpos hL hz hh)
 theorem maskedCellDistance_finite (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (m : ℝ → ℝ) (N : ℕ)
    (σ : ℝ) (J i a : ℕ) (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d))
    (hcover : ∀ b ∈ B, ∀ w : Sphere d,
      ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2)
    (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) (X Y : DyadicCube d)
    (hsep : ∀ᵐ z ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier),
      L ≤ dist z.1 z.2*(2:ℝ)^a) :
    IsFiniteMeasure (maskedCellDistance w₀ Q ρ m N σ J i a B S X Y) := by
  let π := (ρ.restrict X.carrier).prod (ρ.restrict Y.carrier)
  have hbound : ∀ᵐ z ∂π,
      ENNReal.ofReal ((profileModelMass m N a)⁻¹^2 * descriptorPairWeight w₀ Q ρ m N σ J i a B S z) ≤
        ENNReal.ofReal ((profileModelMass m N a)⁻¹^2 * L^(-(((d:ℝ)-1)/2))) := by
    filter_upwards [hsep] with z hz
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (descriptorPairWeight_bounds w₀ Q ρ m N σ J i a B S hcover hd hL z hz).2 (sq_nonneg _))
  let := finite_withDensity_of_bounded π _ ENNReal.ofReal_lt_top hbound
  unfold maskedCellDistance
  infer_instance
 theorem uniform_maskedCellDistance_dominates {σ : ℝ} (hσ : 0 < σ)
    {J : ℕ} (hJ : 0 < J) (hd : 1 ≤ d) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube d), Q.side = 1 →
      ∀ (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (m : ℝ → ℝ)
        (B : Finset PlanarFalconer.PolicyDescriptor), (∀ b ∈ B, descriptorValid N b) →
      ∀ (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)),
      (∀ b ∈ B, ∀ w : Sphere d,
        ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2) →
      ∀ (i a : ℕ) (w₀ : Sphere d) (X Y : List (Fin d → Bool)) (U : ℝ), 0 < U →
      (∀ᵐ z ∂(ρ.restrict (Q.descendant X).carrier).prod (ρ.restrict (Q.descendant Y).carrier),
        0 < dist z.1 z.2*(2:ℝ)^a ∧ dist z.1 z.2*(2:ℝ)^a ≤ U) →
      ENNReal.ofReal ((profileModelMass m N a)⁻¹^2 * U^(-(((d:ℝ)-1)/2))) •
        testedCellDistance ρ ρ (Q.descendant X) (Q.descendant Y)
          (descriptorPairTests w₀ Q ρ (fun u => m (u/N)) N σ J i B) ≤
        maskedCellDistance w₀ Q ρ m N σ J i a B S (Q.descendant X) (Q.descendant Y) := by
  obtain ⟨N₀,h₀⟩ := uniform_descriptorProduct_core (d := d) hσ hJ
  refine ⟨N₀,?_⟩
  intro N hN Q hQ ρ _ m B hB S hS i a w₀ X Y U hU hdist
  have hmem : ∀ᵐ z ∂(ρ.restrict (Q.descendant X).carrier).prod (ρ.restrict (Q.descendant Y).carrier),
      z.1 ∈ Q.carrier ∧ z.2 ∈ Q.carrier := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (Q.descendant X).measurable),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (Q.descendant Y).measurable)] with z hx hy
    exact ⟨Q.descendant_subset X hx,Q.descendant_subset Y hy⟩
  apply maskedCellDistance_dominates w₀ Q ρ m N σ J i a B S _ _ _
    (descriptorPairTests_measurable w₀ Q ρ _ N σ J i B) _ (by positivity)
  · filter_upwards [hmem] with z hz
    intro hzg
    exact ⟨h₀ N hN Q hQ ρ (fun u => m (u/N)) B hB S hS i z.1 hz.1 _
      (fun b hb => (hzg b hb).1),
      h₀ N hN Q hQ ρ (fun u => m (u/N)) B hB S hS i z.2 hz.2 _
      (fun b hb => (hzg b hb).2)⟩
  · filter_upwards [hdist] with z hz
    intro _
    apply Real.rpow_le_rpow_of_nonpos hz.1 hz.2
    have hd' : (1:ℝ) ≤ d := Nat.one_le_cast.mpr hd
    linarith
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
 theorem dominated_real_frequency_band (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {A c : ℝ} (hA : 0 < A) (hc : 0 ≤ c)
    (hdom : μ ≤ ENNReal.ofReal c • ν) :
    ∫ r in Icc (-A) A, ‖charFun μ r‖^2 ≤
      32*A*c^2*PlanarFalconer.binKernelConstant.toReal *
        (ν.prod ν).real {z : ℝ × ℝ | |z.1-z.2| ≤ 1/A} := by
  let F : ℝ × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (1/(1+A*|z.1-z.2|)^2)
  have hp := Measure.prod_mono hdom hdom
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul] at hp
  have hk := lintegral_mono' hp (fun z => le_refl (F z))
  rw [lintegral_smul_measure] at hk
  simp only [smul_eq_mul] at hk
  have hb := PlanarFalconer.real_bin_decaying_self_kernel_bound ν (one_div_pos.mpr hA)
  have he : (fun z : ℝ × ℝ => ENNReal.ofReal (1/(1+|z.1-z.2|/(1/A))^2)) = F := by
    funext z
    simp only [F,div_eq_mul_inv,one_mul,mul_one,inv_inv,mul_comm]
  rw [he] at hb
  have hk' := hk.trans (mul_le_mul_right hb (ENNReal.ofReal c*ENNReal.ofReal c))
  have hh := (PlanarFalconer.distance_band_kernel_bound_ennreal μ hA).trans
    (mul_le_mul_right hk' (ENNReal.ofReal (32*A)))
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top PlanarFalconer.binKernelConstant_ne_top (measure_ne_top (ν.prod ν) _)))) hh
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun r => sq_nonneg ‖charFun μ r‖))] at hr
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc,
    ENNReal.toReal_ofReal (show 0 ≤ 32*A by positivity),measureReal_def,pow_two,mul_assoc] using hr
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
 theorem maskedCellDistance_le_tested (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i a : ℕ)
    (B B' : Finset PlanarFalconer.PolicyDescriptor) (hsub : B' ⊆ B)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d))
    (hcover : ∀ b ∈ B, ∀ w : Sphere d,
      ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2)
    (hd : 1 ≤ d) (X Y : DyadicCube d)
    (hsep : ∀ᵐ z ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier),
      1 ≤ dist z.1 z.2*(2:ℝ)^a)
    (hG : MeasurableSet (descriptorPairTests w₀ Q ρ (fun u => m (u/N)) N σ J (i+1) B')) :
    maskedCellDistance w₀ Q ρ m N σ J i a B S X Y ≤
      ENNReal.ofReal ((profileModelMass m N a)⁻¹^2) •
        testedCellDistance ρ ρ X Y
          (descriptorPairTests w₀ Q ρ (fun u => m (u/N)) N σ J (i+1) B') := by
  let π := (ρ.restrict X.carrier).prod (ρ.restrict Y.carrier)
  let G := descriptorPairTests w₀ Q ρ (fun u => m (u/N)) N σ J (i+1) B'
  let K := ENNReal.ofReal ((profileModelMass m N a)⁻¹^2)
  have hh : π.withDensity (fun z => ENNReal.ofReal ((profileModelMass m N a)⁻¹^2 *
      descriptorPairWeight w₀ Q ρ m N σ J i a B S z)) ≤ K • π.restrict G := by
    rw [← withDensity_const,← withDensity_indicator hG]
    apply withDensity_mono
    filter_upwards [hsep] with z hz
    by_cases hgood : z ∈ G
    · rw [indicator_of_mem hgood]
      apply ENNReal.ofReal_le_ofReal
      have hb := (descriptorPairWeight_bounds w₀ Q ρ m N σ J i a B S hcover hd
        (by norm_num : (0:ℝ) < 1) z hz).2
      simp only [Real.one_rpow] at hb
      exact mul_le_of_le_one_right (sq_nonneg _) hb
    · rw [indicator_of_notMem hgood]
      have hw : descriptorPairWeight w₀ Q ρ m N σ J i a B S z = 0 := by
        by_contra hn
        have hp : descriptorProduct Q ρ (fun u => m (u/N)) N σ J i B S z.1
            (normalizeToSphere w₀ (z.1-z.2)) *
            descriptorProduct Q ρ (fun u => m (u/N)) N σ J i B S z.2
            (normalizeToSphere w₀ (z.1-z.2)) ≠ 0 := by
          intro hp
          apply hn
          simp only [descriptorPairWeight,mul_assoc,hp,mul_zero]
        exact hgood (descriptorPairTests_mono w₀ Q ρ _ N σ J (i+1) hsub
          (descriptorProduct_pair_support w₀ Q ρ _ N σ J i B S hcover hp))
      simp only [hw,mul_zero,ENNReal.ofReal_zero,le_refl]
  have hm := Measure.map_mono hh
    (show Measurable (fun z : Space d × Space d => dist z.1 z.2) by fun_prop)
  rw [Measure.map_smul] at hm
  simpa only [maskedCellDistance,testedCellDistance,testedCellPair,K,π,G] using hm
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d : ℕ}
 theorem masked_distance_low_band (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (m : ℝ → ℝ) (N : ℕ)
    (σ : ℝ) (J i a v : ℕ) (hav : a ≤ v)
    (B B' : Finset PlanarFalconer.PolicyDescriptor) (hsub : B' ⊆ B)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d))
    (hcover : ∀ b ∈ B, ∀ w : Sphere d,
      ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2)
    (hd : 1 ≤ d) (X Y : DyadicCube d)
    (hsep : ∀ᵐ z ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier),
      1 ≤ dist z.1 z.2*(2:ℝ)^a)
    [IsFiniteMeasure (maskedCellDistance w₀ Q ρ m N σ J i a B S X Y)] :
    (1/(2:ℝ)^a) * ∫ r in Icc (-(2:ℝ)^v) ((2:ℝ)^v),
      ‖charFun (maskedCellDistance w₀ Q ρ m N σ J i a B S X Y) r‖^2 ≤
    (32*PlanarFalconer.binKernelConstant.toReal) *
      ((2:ℝ)^N)^(4*m ((a:ℝ)/N))*(2:ℝ)^(v-a) *
      ((testedCellDistance ρ ρ X Y
        (descriptorPairTests w₀ Q ρ (fun u => m (u/N)) N σ J (i+1) B')).prod
        (testedCellDistance ρ ρ X Y
          (descriptorPairTests w₀ Q ρ (fun u => m (u/N)) N σ J (i+1) B'))).real
            {z : ℝ × ℝ | |z.1-z.2| ≤ 100*((d:ℝ)+1)/(2:ℝ)^v} := by
  let θ := testedCellDistance ρ ρ X Y
    (descriptorPairTests w₀ Q ρ (fun u => m (u/N)) N σ J (i+1) B')
  have hdom := maskedCellDistance_le_tested w₀ Q ρ m N σ J i a B B' hsub S hcover hd X Y hsep
    (descriptorPairTests_measurable w₀ Q ρ _ N σ J (i+1) B')
  have hband := dominated_real_frequency_band
    (maskedCellDistance w₀ Q ρ m N σ J i a B S X Y) θ
    (by positivity : 0 < (2:ℝ)^v) (sq_nonneg ((profileModelMass m N a)⁻¹)) hdom
  have hm : (((profileModelMass m N a)⁻¹)^2)^2 = ((2:ℝ)^N)^(4*m ((a:ℝ)/N)) := by
    rw [← pow_mul]
    exact profileModelMass_inverse_four m N a
  rw [hm] at hband
  have hcollision : (θ.prod θ).real {z : ℝ × ℝ | |z.1-z.2| ≤ 1/(2:ℝ)^v} ≤
      (θ.prod θ).real {z : ℝ × ℝ | |z.1-z.2| ≤ 100*((d:ℝ)+1)/(2:ℝ)^v} := by
    apply measureReal_mono (h₂ := measure_ne_top (θ.prod θ) _)
    intro z hz
    change |z.1-z.2| ≤ 1/(2:ℝ)^v at hz
    change |z.1-z.2| ≤ 100*((d:ℝ)+1)/(2:ℝ)^v
    apply hz.trans
    exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) d]) (by positivity)
  have h := hband.trans (mul_le_mul_of_nonneg_left hcollision (by positivity))
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/(2:ℝ)^a)).trans_eq
  rw [show (2:ℝ)^v = (2:ℝ)^a*(2:ℝ)^(v-a) by rw [← pow_add,Nat.add_sub_of_le hav]]
  field_simp
  rfl
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
 theorem policy_masked_distance_low_band {d : ℕ}
    (w₀ : Sphere d) (Q : DyadicCube d) (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (m : ℝ → ℝ) (A : ℕ → ℝ) (N : ℕ) (σ : ℝ) (J i q a t v : ℕ)
    (hav : a ≤ v) (hvt : v ≤ t)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d))
    (hcover : ∀ b ∈ PlanarFalconer.policyDescriptorList A N q a t, ∀ w : Sphere d,
      ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2)
    (hd : 1 ≤ d) (X Y : List (Fin d → Bool))
    (hsep : ∀ᵐ z ∂(ρ.restrict (Q.descendant X).carrier).prod (ρ.restrict (Q.descendant Y).carrier),
      1 ≤ dist z.1 z.2*(2:ℝ)^a)
    [IsFiniteMeasure (policyMaskedDistance w₀ Q ρ m A N σ J i q a t S
      (Q.descendant X) (Q.descendant Y))] :
    (1/(2:ℝ)^a) * ∫ r in Icc (-(2:ℝ)^v) ((2:ℝ)^v),
      ‖charFun (policyMaskedDistance w₀ Q ρ m A N σ J i q a t S
        (Q.descendant X) (Q.descendant Y)) r‖^2 ≤
      (32*PlanarFalconer.binKernelConstant.toReal) *
        (positiveCollisionCount w₀ Q ρ (fun u => m (u/N)) A N σ J (i+1) q a v X Y).toReal := by
  let : IsFiniteMeasure (maskedCellDistance w₀ Q ρ m N σ J i a
      (PlanarFalconer.policyDescriptorList A N q a t) S (Q.descendant X) (Q.descendant Y)) := by
    change IsFiniteMeasure (policyMaskedDistance w₀ Q ρ m A N σ J i q a t S
      (Q.descendant X) (Q.descendant Y))
    infer_instance
  have h := masked_distance_low_band w₀ Q ρ m N σ J i a v hav
    (PlanarFalconer.policyDescriptorList A N q a t)
    (PlanarFalconer.policyDescriptorList A N q a v)
    (PlanarFalconer.policyDescriptorList_mono A (N := N) (q := q) le_rfl hvt)
    S hcover hd (Q.descendant X) (Q.descendant Y) hsep
  simp only [policyMaskedDistance,positiveCollisionCount,policyTestPairs,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (show 0 ≤ (2:ℝ)^(v-a)*((2:ℝ)^N)^(4*m ((a:ℝ)/N)) by positivity)]
  simpa only [measureReal_def,mul_assoc,mul_left_comm,mul_comm] using h
theorem policy_masked_distance_low_frequency {d : ℕ}
    (w₀ : Sphere d) (Q : DyadicCube d) (ρ : Measure (Space d))
    {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam m)
    (A : ℕ → ℝ) (σ : ℝ) (J i q a t : ℕ) (ha : a ≤ N) (hat : a ≤ t)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d))
    (hcover : ∀ b ∈ PlanarFalconer.policyDescriptorList A N q a t, ∀ w : Sphere d,
      ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2)
    (hd : 1 ≤ d) (X Y : List (Fin d → Bool)) (hX : X.length = a) (hY : Y.length = a)
    (hsep : ∀ᵐ z ∂(ρ.restrict (Q.descendant X).carrier).prod (ρ.restrict (Q.descendant Y).carrier),
      1 ≤ dist z.1 z.2*(2:ℝ)^a)
    [IsFiniteMeasure (policyMaskedDistance w₀ Q ρ m A N σ J i q a t S
      (Q.descendant X) (Q.descendant Y))] :
    (1/(2:ℝ)^a) * ∫ r in Icc (-(2:ℝ)^a) ((2:ℝ)^a),
      ‖charFun (policyMaskedDistance w₀ Q ρ m A N σ J i q a t S
        (Q.descendant X) (Q.descendant Y)) r‖^2 ≤
      (32*PlanarFalconer.binKernelConstant.toReal) *
        ((2:ℝ)^N)^(4*((d:ℝ)+1)*lam) := by
  let := hreg.probability
  have h := policy_masked_distance_low_band w₀ Q ρ m A N σ J i q a t a le_rfl hat
    S hcover hd X Y hsep
  have hb := positiveCollisionCount_regularized w₀ Q ρ hreg A σ J (i+1) q (t := a) ha X Y hX hY
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  simp only [Nat.sub_self,pow_zero,one_mul,ENNReal.toReal_ofReal (by positivity :
    0 ≤ ((2:ℝ)^N)^(4*((d:ℝ)+1)*lam))] at hr
  exact h.trans (mul_le_mul_of_nonneg_left hr (by positivity))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d : ℕ}
 theorem DyadicCube.separated_pairs_upper (P Q : DyadicCube d)
    (hP : 0 < P.side) (hQ : Q.side = P.side)
    (hsep : ‖P.center-Q.center‖ ≤ 2000*((d:ℝ)+1)*P.side)
    {x y : Space d} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier) :
    dist x y ≤ 2002*((d:ℝ)+1)*P.side := by
  have hQp : 0 < Q.side := by rwa [hQ]
  have h₁ := P.dist_le hP.le hx (P.center_mem hP)
  have h₂ := Q.dist_le hQp.le (Q.center_mem hQp) hy
  rw [hQ] at h₂
  have hxy : dist x y ≤ dist x P.center+dist P.center Q.center+dist Q.center y :=
    (dist_triangle x P.center y).trans (by
      linarith [dist_triangle P.center Q.center y])
  have hs := mul_le_mul_of_nonneg_right (sqrt_dimension_le d) hP.le
  simp only [dist_eq_norm] at hxy h₁ h₂
  rw [dist_eq_norm]
  linarith
 theorem separated_cell_distance_bounds (Q : DyadicCube d) (hQ : Q.side = 1)
    (a : ℕ) (X Y : List (Fin d → Bool)) (hX : X.length = a) (hY : Y.length = a)
    (hlo : 125*((d:ℝ)+1)*(Q.descendant X).side ≤
      ‖(Q.descendant X).center-(Q.descendant Y).center‖)
    (hhi : ‖(Q.descendant X).center-(Q.descendant Y).center‖ ≤
      2000*((d:ℝ)+1)*(Q.descendant X).side)
    {x y : Space d} (hx : x ∈ (Q.descendant X).carrier) (hy : y ∈ (Q.descendant Y).carrier) :
    100*((d:ℝ)+1) ≤ dist x y*(2:ℝ)^a ∧
      dist x y*(2:ℝ)^a ≤ 2002*((d:ℝ)+1) := by
  have hQpos : 0 < Q.side := by rw [hQ]; norm_num
  have hside : (Q.descendant Y).side = (Q.descendant X).side := by
    rw [Q.descendant_side,Q.descendant_side,hX,hY]
  have hpx : (Q.descendant X).side = 1/(2:ℝ)^a := by rw [Q.descendant_side,hX,hQ]
  have hl := (Q.descendant X).separated_pairs_lower (Q.descendant Y)
    (Q.descendant_side_pos hQpos X) hside hlo hx hy
  have hu := (Q.descendant X).separated_pairs_upper (Q.descendant Y)
    (Q.descendant_side_pos hQpos X) hside hhi hx hy
  rw [hpx,← dist_eq_norm] at hl
  rw [hpx] at hu
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^a)).mp
    simpa only [mul_one,div_eq_mul_inv,mul_assoc,one_mul] using hl
  · apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^a)).mp
    simpa only [mul_one,div_eq_mul_inv,mul_assoc,one_mul] using hu
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
 theorem uniform_policy_prefix_lowpass (d : ℕ) (hd : 1 ≤ d)
    {σ : ℝ} (hσ : 0 < σ) {J : ℕ} (hJ : 0 < J) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (w₀ : Sphere d) (Q : DyadicCube d), Q.side = 1 →
      ∀ (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (m : ℝ → ℝ) (A : ℕ → ℝ)
        (q i a t : ℕ), 0 < q → t ≤ N → a ≤ t →
      ∀ (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)),
      (∀ b ∈ PlanarFalconer.policyDescriptorList A N q a t, ∀ w : Sphere d,
        ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2) →
      ∀ (X Y : List (Fin d → Bool)), X.length = a → Y.length = a →
      125*((d:ℝ)+1)*(Q.descendant X).side ≤
        ‖(Q.descendant X).center-(Q.descendant Y).center‖ →
      ‖(Q.descendant X).center-(Q.descendant Y).center‖ ≤
        2000*((d:ℝ)+1)*(Q.descendant X).side →
      (positiveCollisionCount w₀ Q ρ (fun u => m (u/N)) A N σ J i q a t X Y).toReal ≤
        (C/(2:ℝ)^a) * ∫ r in Icc (-(2:ℝ)^t) ((2:ℝ)^t),
          ‖charFun (policyMaskedDistance w₀ Q ρ m A N σ J i q a t S
            (Q.descendant X) (Q.descendant Y)) r‖^2 := by
  obtain ⟨C₀,hC₀,hband⟩ := dyadic_collision_fourier_of_domination d
  obtain ⟨N₀,h₀⟩ := uniform_maskedCellDistance_dominates hσ hJ hd
  let U : ℝ := 2002*((d:ℝ)+1)
  let c : ℝ := U^(-(((d:ℝ)-1)/2))
  have hU : 0 < U := by dsimp [U]; positivity
  have hc : 0 < c := Real.rpow_pos_of_pos hU _
  refine ⟨C₀/c^2,by positivity,N₀,?_⟩
  intro N hN w₀ Q hQ ρ _ m A q i a t hq ht hat S hcover X Y hX hY hlo hhi
  let B := PlanarFalconer.policyDescriptorList A N q a t
  let π := (ρ.restrict (Q.descendant X).carrier).prod (ρ.restrict (Q.descendant Y).carrier)
  have hgeo : ∀ᵐ z ∂π, 100*((d:ℝ)+1) ≤ dist z.1 z.2*(2:ℝ)^a ∧
      dist z.1 z.2*(2:ℝ)^a ≤ U := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (Q.descendant X).measurable),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (Q.descendant Y).measurable)] with z hx hy
    exact separated_cell_distance_bounds Q hQ a X Y hX hY hlo hhi hx hy
  have hpositive : ∀ᵐ z ∂π, 0 < dist z.1 z.2*(2:ℝ)^a ∧
      dist z.1 z.2*(2:ℝ)^a ≤ U := hgeo.mono fun _ hz =>
    ⟨(by positivity : (0:ℝ) < 100*((d:ℝ)+1)).trans_le hz.1,hz.2⟩
  have hsep : ∀ᵐ z ∂π, 1 ≤ dist z.1 z.2*(2:ℝ)^a := hgeo.mono fun _ hz =>
    (by nlinarith [Nat.cast_nonneg (α := ℝ) d] : (1:ℝ) ≤ 100*((d:ℝ)+1)).trans hz.1
  have hf := maskedCellDistance_finite w₀ Q ρ m N σ J i a B S hcover hd
    (by norm_num : (0:ℝ) < 1) (Q.descendant X) (Q.descendant Y) hsep
  let := hf
  have hdom := h₀ N hN Q hQ ρ m B (fun b hb => policy_descriptor_valid A hq ht hb)
    S hcover i a w₀ X Y U hU hpositive
  have hbound := hband
    (testedCellDistance ρ ρ (Q.descendant X) (Q.descendant Y)
      (descriptorPairTests w₀ Q ρ (fun u => m (u/N)) N σ J i B))
    (maskedCellDistance w₀ Q ρ m N σ J i a B S (Q.descendant X) (Q.descendant Y))
    ((profileModelMass m N a)⁻¹^2*c) (by positivity) hdom a t hat
  have he : ((profileModelMass m N a)⁻¹^2*c)^2 = c^2*((2:ℝ)^N)^(4*m ((a:ℝ)/N)) := by
    rw [mul_pow,← pow_mul,show 2*2 = 4 from rfl,profileModelMass_inverse_four]
    ring
  rw [he] at hbound
  have hn : c^2*(positiveCollisionCount w₀ Q ρ (fun u => m (u/N)) A N σ J i q a t X Y).toReal ≤
      (C₀/(2:ℝ)^a) * ∫ r in Icc (-(2:ℝ)^t) ((2:ℝ)^t),
        ‖charFun (policyMaskedDistance w₀ Q ρ m A N σ J i q a t S
          (Q.descendant X) (Q.descendant Y)) r‖^2 := by
    simp only [positiveCollisionCount,policyTestPairs,policyMaskedDistance,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (show 0 ≤ (2:ℝ)^(t-a)*((2:ℝ)^N)^(4*m ((a:ℝ)/N)) by positivity)]
    simpa only [B,measureReal_def,mul_assoc,mul_left_comm,mul_comm] using hbound
  calc
    _ ≤ ((C₀/(2:ℝ)^a) * ∫ r in Icc (-(2:ℝ)^t) ((2:ℝ)^t),
        ‖charFun (policyMaskedDistance w₀ Q ρ m A N σ J i q a t S
          (Q.descendant X) (Q.descendant Y)) r‖^2)/c^2 :=
      (le_div_iff₀ (sq_pos_of_pos hc)).mpr (by simpa only [mul_comm] using hn)
    _ = _ := by ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric
variable {d : ℕ}
theorem DyadicCube.point_center_bound (P : DyadicCube d) (hP : 0 < P.side)
    {ℓ : ℝ} (hside : P.side ≤ ℓ) {x : Space d} (hx : x ∈ P.carrier) :
    dist x P.center ≤ ((d:ℝ)+1)*ℓ := by
  exact (P.dist_le hP.le hx (P.center_mem hP)).trans
    ((mul_le_mul_of_nonneg_left hside (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (sqrt_dimension_le d) (hP.le.trans hside)))
theorem DyadicCube.far_centers_force_far_points (P Q : DyadicCube d)
    (hP : 0 < P.side) (hQ : 0 < Q.side) {ℓ : ℝ}
    (hPs : P.side ≤ ℓ) (hQs : Q.side ≤ ℓ)
    (hfar : 10*((d:ℝ)+1)*ℓ < dist P.center Q.center)
    {x y : Space d} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier) :
    8*((d:ℝ)+1)*ℓ < dist x y := by
  have hpx := P.point_center_bound hP hPs hx
  have hqy := Q.point_center_bound hQ hQs hy
  have ht := (dist_triangle P.center x Q.center).trans
    (add_le_add (le_refl _) (dist_triangle x y Q.center))
  rw [dist_comm P.center x] at ht
  linarith
theorem DyadicCube.comparable_points_separate_cells (P Q : DyadicCube d)
    (hP : 0 < P.side) (hQ : 0 < Q.side) {ℓ : ℝ}
    (hPs : P.side ≤ ℓ) (hQs : Q.side ≤ ℓ)
    {x y : Space d} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier)
    (hlo : 256*((d:ℝ)+1)*ℓ < dist x y)
    (hhi : dist x y ≤ 1024*((d:ℝ)+1)*ℓ) :
    250*((d:ℝ)+1)*ℓ ≤ dist P.center Q.center ∧
      dist P.center Q.center ≤ 1100*((d:ℝ)+1)*ℓ := by
  have hpx := P.point_center_bound hP hPs hx
  have hqy := Q.point_center_bound hQ hQs hy
  have hℓ : 0 < ℓ := hP.trans_le hPs
  have hdim : 0 < ((d:ℝ)+1)*ℓ := by positivity
  have ht₁ := (dist_triangle P.center x Q.center).trans
    (add_le_add (le_refl _) (dist_triangle x y Q.center))
  have ht₂ := (dist_triangle x P.center y).trans
    (add_le_add (le_refl _) (dist_triangle P.center Q.center y))
  rw [dist_comm P.center x] at ht₁
  rw [dist_comm Q.center y] at ht₂
  constructor <;> linarith
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem comparable_displacement_depth_dimensional (d : ℕ)
    {d₁ d₂ : ℝ} {a h : ℕ}
    (hupper : max d₁ d₂ ≤ 2*((d:ℝ)+1)*(2:ℝ)^(-(a:ℝ)))
    (hfar : 8*((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ)) < max d₁ d₂)
    (hc₁ : max d₁ d₂ ≤ 2*d₁) (hc₂ : max d₁ d₂ ≤ 2*d₂) :
    ∃ b : ℕ, a+9 ≤ b ∧ b ≤ h+6 ∧
      (256*((d:ℝ)+1)*(2:ℝ)^(-(b:ℝ)) < d₁ ∧
        d₁ ≤ 1024*((d:ℝ)+1)*(2:ℝ)^(-(b:ℝ))) ∧
      (256*((d:ℝ)+1)*(2:ℝ)^(-(b:ℝ)) < d₂ ∧
        d₂ ≤ 1024*((d:ℝ)+1)*(2:ℝ)^(-(b:ℝ))) := by
  have hd : 0 < (d:ℝ)+1 := by positivity
  have he : max (d₁/((d:ℝ)+1)) (d₂/((d:ℝ)+1)) =
      max d₁ d₂/((d:ℝ)+1) := max_div_div_right hd.le _ _
  have hu : max (d₁/((d:ℝ)+1)) (d₂/((d:ℝ)+1)) ≤ 2*(2:ℝ)^(-(a:ℝ)) := by
    rw [he]
    apply (div_le_iff₀ hd).mpr
    nlinarith [hupper]
  have hs : 16*(2:ℝ)^(-((h+1:ℕ):ℝ)) <
      max (d₁/((d:ℝ)+1)) (d₂/((d:ℝ)+1)) := by
    rw [he]
    have hp : (2:ℝ)^(-((h+1:ℕ):ℝ)) = (2:ℝ)^(-(h:ℝ))/2 := by
      rw [Nat.cast_add,Nat.cast_one,neg_add,Real.rpow_add (by norm_num)]
      norm_num [div_eq_mul_inv]
    rw [hp]
    apply (lt_div_iff₀ hd).mpr
    nlinarith [hfar]
  have hc₁' : max (d₁/((d:ℝ)+1)) (d₂/((d:ℝ)+1)) ≤ 2*(d₁/((d:ℝ)+1)) := by
    rw [he]
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hc₁ hd.le
  have hc₂' : max (d₁/((d:ℝ)+1)) (d₂/((d:ℝ)+1)) ≤ 2*(d₂/((d:ℝ)+1)) := by
    rw [he]
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hc₂ hd.le
  obtain ⟨b,hba,hbh,hb₁,hb₂⟩ :=
    PlanarFalconer.comparable_displacement_depth hu hs hc₁' hc₂'
  refine ⟨b,hba,by omega,?_,?_⟩
  · constructor
    · have hh := (lt_div_iff₀ hd).mp hb₁.1
      nlinarith [hh]
    · have hh := (div_le_iff₀ hd).mp hb₁.2
      nlinarith [hh]
  · constructor
    · have hh := (lt_div_iff₀ hd).mp hb₂.1
      nlinarith [hh]
    · have hh := (div_le_iff₀ hd).mp hb₂.2
      nlinarith [hh]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem comparableLengthBand_measurable (d b : ℕ) :
    MeasurableSet (comparableLengthBand d b) := by
  have h₁ : Measurable (fun z : (Space d × Space d) × (Space d × Space d) =>
      dist z.1.1 z.1.2) := by fun_prop
  have h₂ : Measurable (fun z : (Space d × Space d) × (Space d × Space d) =>
      dist z.2.1 z.2.2) := by fun_prop
  exact ((measurableSet_lt measurable_const h₁).inter
    (measurableSet_le h₁ measurable_const)).inter
    ((measurableSet_lt measurable_const h₂).inter
      (measurableSet_le h₂ measurable_const))
theorem comparableFarRegion_measurable (d a h : ℕ) :
    MeasurableSet (comparableFarRegion d a h) := by
  have h₁ : Measurable (fun z : (Space d × Space d) × (Space d × Space d) =>
      dist z.1.1 z.1.2) := by fun_prop
  have h₂ : Measurable (fun z : (Space d × Space d) × (Space d × Space d) =>
      dist z.2.1 z.2.2) := by fun_prop
  have hm := h₁.max h₂
  exact (measurableSet_le hm measurable_const).inter
    ((measurableSet_lt measurable_const hm).inter
      ((measurableSet_le hm (measurable_const.mul h₁)).inter
        (measurableSet_le hm (measurable_const.mul h₂))))
theorem comparableFarRegion_covered (d a h : ℕ)
    {z : (Space d × Space d) × (Space d × Space d)}
    (hz : z ∈ comparableFarRegion d a h) :
    ∃ b ∈ Finset.Icc (a+9) (h+6), z ∈ comparableLengthBand d b := by
  obtain ⟨b,hba,hbh,h₁,h₂⟩ := comparable_displacement_depth_dimensional d hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  exact ⟨b,Finset.mem_Icc.mpr ⟨hba,hbh⟩,h₁,h₂⟩
theorem comparableLengthBand_dist_lower {d b : ℕ}
    {z : (Space d × Space d) × (Space d × Space d)}
    (hz : z ∈ comparableLengthBand d b) :
    (2:ℝ)^(-(b:ℝ)) ≤ dist z.1.1 z.1.2 ∧
      (2:ℝ)^(-(b:ℝ)) ≤ dist z.2.1 z.2.2 := by
  have hp : 0 ≤ (2:ℝ)^(-(b:ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hd : 1 ≤ 256*((d:ℝ)+1) := by have h := Nat.cast_nonneg (α := ℝ) d; linarith
  have hscale := mul_le_mul_of_nonneg_right hd hp
  exact ⟨(by simpa only [one_mul] using hscale.trans hz.1.1.le),
    (by simpa only [one_mul] using hscale.trans hz.2.1.le)⟩
theorem comparableLengthBand_descendants {d a b : ℕ} (Q : DyadicCube d)
    (hQ : Q.side = 1) (X Y : List (Fin d → Bool))
    (hX : X.length = a) (hY : Y.length = a) (hab : a ≤ b)
    {z : (Space d × Space d) × (Space d × Space d)}
    (hz : z ∈ comparableLengthBand d b) :
    (256*((d:ℝ)+1)*((Q.descendant X).side/(2:ℝ)^(b-a)) < dist z.1.1 z.1.2 ∧
      dist z.1.1 z.1.2 ≤ 1024*((d:ℝ)+1)*((Q.descendant X).side/(2:ℝ)^(b-a))) ∧
    (256*((d:ℝ)+1)*((Q.descendant Y).side/(2:ℝ)^(b-a)) < dist z.2.1 z.2.2 ∧
      dist z.2.1 z.2.2 ≤ 1024*((d:ℝ)+1)*((Q.descendant Y).side/(2:ℝ)^(b-a))) := by
  rwa [descendant_common_band_scale Q hQ X hX hab,
    descendant_common_band_scale Q hQ Y hY hab]
theorem lintegral_comparable_bands_le (d a h : ℕ)
    (μ : Measure ((Space d × Space d) × (Space d × Space d)))
    (F : ((Space d × Space d) × (Space d × Space d)) → ℝ≥0∞)
    {U : Set ((Space d × Space d) × (Space d × Space d))}
    (hU : U ⊆ comparableFarRegion d a h) :
    (∫⁻ z in U, F z ∂μ) ≤ ∑ b ∈ Finset.Icc (a+9) (h+6),
      ∫⁻ z in U ∩ comparableLengthBand d b, F z ∂μ := by
  let B := Finset.Icc (a+9) (h+6)
  have hcover : U ⊆ ⋃ b : B, U ∩ comparableLengthBand d b.1 := by
    intro z hz
    obtain ⟨b,hb,hzb⟩ := comparableFarRegion_covered d a h (hU hz)
    exact mem_iUnion.mpr ⟨⟨b,hb⟩,hz,hzb⟩
  calc
    _ ≤ ∫⁻ z in ⋃ b : B, U ∩ comparableLengthBand d b.1, F z ∂μ :=
      lintegral_mono' (Measure.restrict_mono_set μ hcover) (fun _ => le_rfl)
    _ ≤ ∑' b : B, ∫⁻ z in U ∩ comparableLengthBand d b.1, F z ∂μ :=
      lintegral_iUnion_le _ _
    _ = _ := by rw [tsum_fintype]; exact Finset.sum_attach B (fun b => ∫⁻ z in U ∩ comparableLengthBand d b, F z ∂μ)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem DyadicCube.pair_restrict_occupiedPaths {d : ℕ} (P : DyadicCube d)
    (μ : Measure (Space d)) [IsFiniteMeasure μ] (n : ℕ) :
    (μ.restrict P.carrier).prod (μ.restrict P.carrier) =
      ∑ u ∈ P.occupiedPaths μ n ×ˢ P.occupiedPaths μ n,
        (μ.restrict (P.descendant u.1).carrier).prod (μ.restrict (P.descendant u.2).carrier) := by
  rw [P.restrict_occupiedPaths μ n,PlanarFalconer.finite_measure_prod_sum,Finset.sum_product]
theorem originalFourPointMeasure_partition {d : ℕ} (P Q : DyadicCube d)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (n : ℕ) :
    originalFourPointMeasure P Q μ ν =
      ∑ u ∈ P.occupiedPaths μ n ×ˢ P.occupiedPaths μ n,
        ∑ v ∈ Q.occupiedPaths ν n ×ˢ Q.occupiedPaths ν n,
          fourPointChildMeasure P Q μ ν u v := by
  rw [originalFourPointMeasure,P.pair_restrict_occupiedPaths μ n,
    Q.pair_restrict_occupiedPaths ν n,PlanarFalconer.finite_measure_prod_sum]
  rfl
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem farDisplacementRegion_measurable (d a h : ℕ) :
    MeasurableSet (farDisplacementRegion d a h) := by
  have hm : Measurable (fun z : (Space d × Space d) × (Space d × Space d) =>
      max (dist z.1.1 z.1.2) (dist z.2.1 z.2.2)) := by fun_prop
  exact (measurableSet_le hm measurable_const).inter
    (measurableSet_lt measurable_const hm)
theorem sum_pair_reassociate {α β M : Type} [AddCommMonoid M]
    (A : Finset α) (B : Finset β) (F : (α × α) → (β × β) → M) :
    (∑ row ∈ A ×ˢ B, ∑ col ∈ A ×ˢ B, F (row.1,col.1) (row.2,col.2)) =
      ∑ u ∈ A ×ˢ A, ∑ v ∈ B ×ˢ B, F u v := by
  simp only [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_comm
 theorem originalFourPoint_lintegral_rows {d : ℕ} (P Q : DyadicCube d)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (n : ℕ) (U : Set ((Space d × Space d) × (Space d × Space d)))
    (F : ((Space d × Space d) × (Space d × Space d)) → ℝ≥0∞) :
    (∑ row ∈ P.occupiedPaths μ n ×ˢ Q.occupiedPaths ν n,
      ∑ col ∈ P.occupiedPaths μ n ×ˢ Q.occupiedPaths ν n,
        ∫⁻ z in U, F z ∂fourPointChildMeasure P Q μ ν (row.1,col.1) (row.2,col.2)) =
      ∫⁻ z in U, F z ∂originalFourPointMeasure P Q μ ν := by
  rw [sum_pair_reassociate (P.occupiedPaths μ n) (Q.occupiedPaths ν n)
    (fun u v => ∫⁻ z in U, F z ∂fourPointChildMeasure P Q μ ν u v),
    originalFourPointMeasure_partition P Q μ ν n]
  simp only [PlanarFalconer.finite_measure_restrict_sum,lintegral_finsetSum_measure]
 theorem fourPointChildMeasure_far_support {d a h : ℕ}
    (Q : DyadicCube d) (hQ : Q.side = 1) (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (hah : a ≤ h) (X Y : List (Fin d → Bool)) (hX : X.length = a) (hY : Y.length = a)
    (row col : List (Fin d → Bool) × List (Fin d → Bool))
    (hrow : row ∈ (Q.descendant X).occupiedPaths ρ (h-a) ×ˢ (Q.descendant Y).occupiedPaths ρ (h-a))
    (hcol : col ∈ (Q.descendant X).occupiedPaths ρ (h-a) ×ˢ (Q.descendant Y).occupiedPaths ρ (h-a))
    (hfar : ¬nearDyadicEdge (Q.descendant X) (Q.descendant Y)
      (10*((d:ℝ)+1)/(2:ℝ)^h) row col) :
    ∀ᵐ z ∂fourPointChildMeasure (Q.descendant X) (Q.descendant Y) ρ ρ
      (row.1,col.1) (row.2,col.2), z ∈ farDisplacementRegion d a h := by
  have hQpos : 0 < Q.side := by rw [hQ]; norm_num
  have hside (Z : List (Fin d → Bool)) (hZ : Z.length = a) :
      (Q.descendant Z).side = (2:ℝ)^(-(a:ℝ)) := by
    rw [Q.descendant_side,hQ,hZ,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_natCast,one_div]
  have hchild (Z : List (Fin d → Bool)) (hZ : Z.length = a)
      (p : List (Fin d → Bool)) (hp : p ∈ (Q.descendant Z).occupiedPaths ρ (h-a)) :
      ((Q.descendant Z).descendant p).side = (2:ℝ)^(-(h:ℝ)) := by
    rw [(Q.descendant Z).descendant_side,
      (mem_cubePaths _ _ _).mp (Finset.mem_filter.mp hp).1,
      Q.descendant_side,hQ,hZ,div_div,← pow_add,Nat.add_sub_of_le hah,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div]
  obtain ⟨hr₁,hr₂⟩ := Finset.mem_product.mp hrow
  obtain ⟨hc₁,hc₂⟩ := Finset.mem_product.mp hcol
  unfold fourPointChildMeasure
  rw [Measure.prod_restrict,Measure.prod_restrict,Measure.prod_restrict]
  filter_upwards [ae_restrict_mem
    ((((Q.descendant X).descendant row.1).measurable.prod
      ((Q.descendant X).descendant col.1).measurable).prod
      (((Q.descendant Y).descendant row.2).measurable.prod
        ((Q.descendant Y).descendant col.2).measurable))] with z hz
  have hu (Z : List (Fin d → Bool)) (hZ : Z.length = a)
      (p q : List (Fin d → Bool)) (x y : Space d)
      (hx : x ∈ ((Q.descendant Z).descendant p).carrier)
      (hy : y ∈ ((Q.descendant Z).descendant q).carrier) :
      dist x y ≤ 2*((d:ℝ)+1)*(2:ℝ)^(-(a:ℝ)) := by
    have h := (Q.descendant Z).dist_le (Q.descendant_side_pos hQpos Z).le
      ((Q.descendant Z).descendant_subset p hx) ((Q.descendant Z).descendant_subset q hy)
    rw [hside Z hZ] at h
    have h' := mul_le_mul_of_nonneg_right (sqrt_dimension_le d)
      (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (-(a:ℝ)))
    have hd : 0 ≤ ((d:ℝ)+1)*(2:ℝ)^(-(a:ℝ)) := by positivity
    linarith
  refine ⟨max_le (hu X hX row.1 col.1 _ _ hz.1.1 hz.1.2)
    (hu Y hY row.2 col.2 _ _ hz.2.1 hz.2.2),?_⟩
  have hτ : 10*((d:ℝ)+1)/(2:ℝ)^h = 10*((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,div_eq_mul_inv]
  have hnot : ¬(dist ((Q.descendant X).descendant row.1).center
        ((Q.descendant X).descendant col.1).center ≤ 10*((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ)) ∧
      dist ((Q.descendant Y).descendant row.2).center
        ((Q.descendant Y).descendant col.2).center ≤ 10*((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ))) := by
    simpa only [nearDyadicEdge,hτ,dist_eq_norm,norm_sub_rev] using hfar
  by_cases hx : dist ((Q.descendant X).descendant row.1).center
      ((Q.descendant X).descendant col.1).center ≤ 10*((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ))
  · have hy := lt_of_not_ge (fun hy => hnot ⟨hx,hy⟩)
    have hg := DyadicCube.far_centers_force_far_points _ _
      ((Q.descendant Y).descendant_side_pos (Q.descendant_side_pos hQpos Y) row.2)
      ((Q.descendant Y).descendant_side_pos (Q.descendant_side_pos hQpos Y) col.2)
      (hchild Y hY row.2 hr₂).le (hchild Y hY col.2 hc₂).le hy hz.2.1 hz.2.2
    exact hg.trans_le (le_max_right _ _)
  · have hg := DyadicCube.far_centers_force_far_points _ _
      ((Q.descendant X).descendant_side_pos (Q.descendant_side_pos hQpos X) row.1)
      ((Q.descendant X).descendant_side_pos (Q.descendant_side_pos hQpos X) col.1)
      (hchild X hX row.1 hr₁).le (hchild X hX col.1 hc₁).le (lt_of_not_ge hx) hz.1.1 hz.1.2
    exact hg.trans_le (le_max_left _ _)
 theorem originalFourPoint_far_rows_le {d a h : ℕ}
    (Q : DyadicCube d) (hQ : Q.side = 1) (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (hah : a ≤ h) (X Y : List (Fin d → Bool)) (hX : X.length = a) (hY : Y.length = a)
    (F : ((Space d × Space d) × (Space d × Space d)) → ℝ≥0∞) :
    (∑ row ∈ (Q.descendant X).occupiedPaths ρ (h-a) ×ˢ (Q.descendant Y).occupiedPaths ρ (h-a),
      ∑ col ∈ (Q.descendant X).occupiedPaths ρ (h-a) ×ˢ (Q.descendant Y).occupiedPaths ρ (h-a),
        if nearDyadicEdge (Q.descendant X) (Q.descendant Y) (10*((d:ℝ)+1)/(2:ℝ)^h) row col
        then 0 else ∫⁻ z, F z ∂fourPointChildMeasure (Q.descendant X) (Q.descendant Y)
          ρ ρ (row.1,col.1) (row.2,col.2)) ≤
      ∫⁻ z in farDisplacementRegion d a h, F z
        ∂originalFourPointMeasure (Q.descendant X) (Q.descendant Y) ρ ρ := by
  rw [← originalFourPoint_lintegral_rows (Q.descendant X) (Q.descendant Y) ρ ρ (h-a)]
  apply Finset.sum_le_sum
  intro row hr
  apply Finset.sum_le_sum
  intro col hc
  by_cases hf : nearDyadicEdge (Q.descendant X) (Q.descendant Y) (10*((d:ℝ)+1)/(2:ℝ)^h) row col
  · simp only [if_pos hf]; exact bot_le
  · rw [if_neg hf,Measure.restrict_eq_self_of_ae_mem
      (fourPointChildMeasure_far_support Q hQ ρ hah X Y hX hY row col hr hc hf)]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
 theorem actualStationaryCoefficient_bound (m j : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (B : Space (m+3) → ℂ), ContDiff ℝ ∞ B →
      ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ t ≤ 2*j, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ t B w‖ ≤ C*D^t) →
      ∀ e : Sphere (m+3), ‖actualStationaryCoefficient m j B e‖ ≤ H*C*D^(2*j) := by
  obtain ⟨L,hL,hbound⟩ := pole_quadratic_amplitude_budget m (2*j)
  let q : ℂ := sphereStationaryConstant (m+2)/((2*Complex.I)^j*(j.factorial:ℂ))
  refine ⟨‖q‖*((m+2:ℕ):ℝ)^j*L,by positivity,?_⟩
  intro B hB C D hC hD hb e
  let a : Space (m+2) → ℂ := quadraticAmplitude m
    (fun w => poleLocalizedAmbient e B (sphereMap (stationaryPoleRotation e) w))
  have ha : ContDiff ℝ ∞ a := poleLocalized_quadratic_contDiff m e hB
  have hc : actualStationaryCoefficient m j B e = quadraticJetCoefficient j a := by
    dsimp [a]
    rw [← actualStationaryCoefficient_eq m j (poleLocalizedAmbient e B) e,
      poleLocalizedAmbient_coefficient]
  have hΔ := euclidean_iterated_laplacian_derivative_bound ha j 0 (0:Space (m+2))
  simp only [norm_iteratedFDeriv_zero] at hΔ
  have h0 := hbound e B hB C D hC hD hb (0+2*j) (by omega) 0
  have htotal := hΔ.trans (mul_le_mul_of_nonneg_left h0 (by positivity))
  rw [hc,quadraticJetCoefficient,norm_mul]
  exact (mul_le_mul_of_nonneg_left htotal (norm_nonneg q)).trans_eq (by ring)
 theorem normalizedStationaryCoefficient_bound (m j : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (B : Space (m+3) → ℂ), ContDiff ℝ ∞ B →
      ∀ C D Λ : ℝ, 0 ≤ C → 1 ≤ D → 0 < Λ → D^2 ≤ Λ →
      (∀ t ≤ 2*j, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ t B w‖ ≤ C*D^t) →
      ∀ e : Sphere (m+3), ‖normalizedStationaryCoefficient m j Λ B e‖ ≤ H*C := by
  obtain ⟨H,hH,hb⟩ := actualStationaryCoefficient_bound m j
  refine ⟨H,hH,?_⟩
  intro B hB C D Λ hC hD hΛ hscale hder e
  rw [normalizedStationaryCoefficient,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hΛ.le _))]
  have hpow : D^(2*j) ≤ Λ^j := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hscale j
  calc
    _ ≤ (Λ^j)⁻¹*(H*C*D^(2*j)) :=
      mul_le_mul_of_nonneg_left (hb B hB C D hC hD hder e) (by positivity)
    _ ≤ (Λ^j)⁻¹*(H*C*Λ^j) := by gcongr
    _ = H*C := by field_simp
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem stationaryPhase_star (t : ℝ) : star (stationaryPhase t) = stationaryPhase (-t) := by
  change (starRingEnd ℂ) (Complex.exp (Complex.I*(t : ℂ))) = _
  rw [← Complex.exp_conj]
  simp only [stationaryPhase,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg]
  congr 1
  ring
theorem stationaryPhase_mul (s t : ℝ) :
    stationaryPhase s*stationaryPhase t = stationaryPhase (s+t) := by
  rw [stationaryPhase,stationaryPhase,← Complex.exp_add,stationaryPhase]
  congr 1
  push_cast
  ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
theorem signedStationaryCoefficient_bound (m j : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (B : Space (m+3) → ℂ), ContDiff ℝ ∞ B →
      ∀ C D Λ : ℝ, 0 ≤ C → 1 ≤ D → 0 < Λ → D^2 ≤ Λ →
      (∀ t ≤ 2*j, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ t B w‖ ≤ C*D^t) →
      ∀ (e : Sphere (m+3)) (outgoing : Bool),
        ‖signedStationaryCoefficient m j Λ B e outgoing‖ ≤ H*C := by
  obtain ⟨H,hH,hb⟩ := normalizedStationaryCoefficient_bound m j
  refine ⟨H,hH,?_⟩
  intro B hB C D Λ hC hD hΛ hscale hder e outgoing
  cases outgoing with
  | false =>
    simp only [signedStationaryCoefficient,Bool.false_eq_true,ite_false,norm_star]
    apply hb (antipodalConjugate B) (antipodalConjugate_contDiff hB)
      C D Λ hC hD hΛ hscale
    intro t ht w
    rw [antipodalConjugate_derivative_norm]
    exact hder t ht (oppositePole w)
  | true =>
    exact hb B hB C D Λ hC hD hΛ hscale hder e
theorem normalizedStationaryCoefficient_scale (m j : ℕ) (R d s : ℝ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3)) :
    normalizedStationaryCoefficient m j (R*s*d) B e =
      ((s^j)⁻¹:ℝ)*normalizedStationaryCoefficient m j (R*d) B e := by
  have hp : (R*s*d)^j = s^j*(R*d)^j := by ring
  simp only [normalizedStationaryCoefficient,hp,mul_inv_rev,Complex.ofReal_mul]
  ring
theorem signedStationaryCoefficient_scale (m j : ℕ) (R d s : ℝ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3)) (outgoing : Bool) :
    signedStationaryCoefficient m j (R*s*d) B e outgoing =
      ((s^j)⁻¹:ℝ)*signedStationaryCoefficient m j (R*d) B e outgoing := by
  cases outgoing <;>
    simp only [signedStationaryCoefficient,Bool.false_eq_true,ite_false,ite_true,
      normalizedStationaryCoefficient_scale,star_mul']
  rw [show star (((s^j)⁻¹:ℝ):ℂ) = (((s^j)⁻¹:ℝ):ℂ) from Complex.conj_ofReal _]
theorem directStationarySum_normalized (m J : ℕ) {Λ : ℝ} (hΛ : 0 < Λ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3)) :
    directStationarySum m J Λ B e =
      ∑ j ∈ Finset.range J, normalizedStationaryCoefficient m j Λ B e := by
  apply Finset.sum_congr rfl
  intro j _
  simp only [normalizedStationaryCoefficient,Real.rpow_neg hΛ.le,Real.rpow_natCast]
theorem stationarySphereApprox_signed (m J : ℕ) {Λ : ℝ} (hΛ : 0 < Λ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3)) :
    stationarySphereApprox m J Λ B e =
      ((Λ^(-((m+2:ℕ):ℝ)/2):ℝ):ℂ)*
        (stationaryPhase Λ*(∑ j ∈ Finset.range J, signedStationaryCoefficient m j Λ B e true)+
          stationaryPhase (-Λ)*(∑ j ∈ Finset.range J, signedStationaryCoefficient m j Λ B e false)) := by
  rw [stationarySphereApprox,directStationarySum_normalized m J hΛ,
    directStationarySum_normalized m J hΛ]
  simp only [signedStationaryCoefficient,ite_true,Bool.false_eq_true,ite_false,neg_div]
  change ((Λ^(-(((m+2:ℕ):ℝ)/2)):ℝ):ℂ)*
    (stationaryPhase Λ*_+star (stationaryPhase Λ*_)) = _
  rw [star_mul',stationaryPhase_star,star_sum]
theorem DescriptorJetSymbol.signed_stationary_support {m K L : ℕ}
    {F : Finset PlanarFalconer.PolicyDescriptor} {Dq : ℝ}
    (f : DescriptorJetSymbol (m+1) K L F Dq)
    (Q : DyadicCube (m+3)) (ρ : MeasureTheory.Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere (m+3)))
    (A : ℝ) (x y : Space (m+3)) (w : Sphere (m+3)) (j : ℕ) (Λ : ℝ) (outgoing : Bool)
    (hne : signedStationaryCoefficient m j Λ
      (f.pairAmbient Q ρ profile N σ J i S A x y) w outgoing ≠ 0) :
    ∀ b ∈ F, (x,w) ∈ descriptorEndpointGood Q ρ profile N σ J (i+1) b ∧
      (y,w) ∈ descriptorEndpointGood Q ρ profile N σ J (i+1) b := by
  cases outgoing with
  | false =>
    apply f.pair_incoming_stationary_support Q ρ profile N σ J i S A x y w j
    intro hz
    exact hne (by simp only [signedStationaryCoefficient,Bool.false_eq_true,ite_false,
      normalizedStationaryCoefficient,hz,mul_zero,star_zero])
  | true =>
    apply f.pair_stationary_support Q ρ profile N σ J i S A x y w j
    intro hz
    exact hne (by simp only [signedStationaryCoefficient,ite_true,
      normalizedStationaryCoefficient,hz,mul_zero])
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem stationarySign_cases (outgoing : Bool) :
    stationarySign outgoing = 1 ∨ stationarySign outgoing = -1 := by
  cases outgoing <;> simp [stationarySign]
theorem signed_radial_kernel (m j k : ℕ) {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (B G : Space (m+3) → ℂ),
      ContDiff ℝ ∞ B → ContDiff ℝ ∞ G →
      ∀ C E D R d₁ d₂ : ℝ, 0 ≤ C → 0 ≤ E → 1 ≤ D →
      0 < R → 0 < d₁ → 0 < d₂ → D^2 ≤ R*d₁ → D^2 ≤ R*d₂ →
      (∀ t ≤ 2*j, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ t B w‖ ≤ C*D^t) →
      (∀ t ≤ 2*k, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ t G w‖ ≤ E*D^t) →
      ∀ (e f : Sphere (m+3)) (ε η : Bool),
      ‖PlanarFalconer.radialPhaseIntegral (signedRadialCoefficient m j k Ψ B G e f R d₁ d₂ ε η)
        (R*(stationarySign ε*d₁+stationarySign η*d₂))‖ ≤
      H*C*E*((R*d₁)^(-((m+2:ℕ):ℝ)/2)*(R*d₂)^(-((m+2:ℕ):ℝ)/2))/
        (1+R*|d₁-d₂|)^2 := by
  obtain ⟨Hj,hHj,hj⟩ := signedStationaryCoefficient_bound m j
  obtain ⟨Hk,hHk,hk⟩ := signedStationaryCoefficient_bound m k
  obtain ⟨P,hP,hprofile⟩ := PlanarFalconer.radialStationaryProfile_derivatives hΨ hs
    (-((m+2:ℕ):ℝ)-(j:ℝ)-(k:ℝ)) 2
  refine ⟨15*(Hj*Hk*P),by positivity,?_⟩
  intro B G hB hG C E D R d₁ d₂ hC hE hD hR hd₁ hd₂ hD₁ hD₂ hb hg e f ε η
  let S := (R*d₁)^(-((m+2:ℕ):ℝ)/2)*(R*d₂)^(-((m+2:ℕ):ℝ)/2)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let a := signedRadialCoefficient m j k Ψ B G e f R d₁ d₂ ε η
  have ha : ContDiff ℝ ∞ a := contDiff_const.mul
    (PlanarFalconer.radialStationaryProfile_contDiff hΨ hs _)
  have has : tsupport a ⊆ Icc (1/4:ℝ) 4 :=
    tsupport_mul_subset_right.trans (PlanarFalconer.radialStationaryProfile_tsupport hs _)
  have hcoeff : ‖signedStationaryCoefficient m j (R*d₁) B e ε*
      signedStationaryCoefficient m k (R*d₂) G f η‖ ≤ (Hj*C)*(Hk*E) := by
    rw [norm_mul]
    exact mul_le_mul (hj B hB C D (R*d₁) hC hD (mul_pos hR hd₁) hD₁ hb e ε)
      (hk G hG E D (R*d₂) hE hD (mul_pos hR hd₂) hD₂ hg f η)
      (norm_nonneg _) (mul_nonneg hHj hC)
  have hab (l : ℕ) (hl : l ≤ 2) (s : ℝ) :
      ‖iteratedDeriv l a s‖ ≤ (Hj*Hk*P*C*E)*S := by
    change ‖iteratedDeriv l (fun t => ((S:ℂ)*
      (signedStationaryCoefficient m j (R*d₁) B e ε*
        signedStationaryCoefficient m k (R*d₂) G f η))*
          PlanarFalconer.radialStationaryProfile Ψ _ t) s‖ ≤ _
    rw [iteratedDeriv_const_mul_field,norm_mul,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hS]
    calc
      _ ≤ (S*((Hj*C)*(Hk*E)))*P :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcoeff hS)
          (hprofile l hl s) (norm_nonneg _)
          (mul_nonneg hS (mul_nonneg (mul_nonneg hHj hC) (mul_nonneg hHk hE)))
      _ = _ := by ring
  have hzero (s : ℝ) : ‖a s‖ ≤ (Hj*Hk*P*C*E)*S := by
    simpa only [iteratedDeriv_zero] using hab 0 (by omega) s
  have h := PlanarFalconer.angular_radial_kernel_bound ha has (by positivity) hS
    hR.le hd₁.le hd₂.le (stationarySign_cases ε) (stationarySign_cases η) hzero (hab 2 le_rfl)
  apply h.trans_eq
  dsimp [S]
  ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem singleSignedRadial_derivatives (m j n : ℕ) {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (B : Space (m+3) → ℂ), ContDiff ℝ ∞ B →
      ∀ C D Λ : ℝ, 0 ≤ C → 1 ≤ D → 0 < Λ → D^2 ≤ Λ →
      (∀ t ≤ 2*j, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ t B w‖ ≤ C*D^t) →
      ∀ (e : Sphere (m+3)) (ε : Bool),
      ContDiff ℝ ∞ (singleSignedRadialCoefficient m j Ψ B e Λ ε) ∧
      tsupport (singleSignedRadialCoefficient m j Ψ B e Λ ε) ⊆ Icc (1/4:ℝ) 4 ∧
      ∀ t ≤ n, ∀ s, ‖iteratedDeriv t (singleSignedRadialCoefficient m j Ψ B e Λ ε) s‖ ≤
        H*C*Λ^(-((m+2:ℕ):ℝ)/2) := by
  obtain ⟨H,hH,hcoeff⟩ := signedStationaryCoefficient_bound m j
  obtain ⟨P,hP,hprofile⟩ := PlanarFalconer.radialStationaryProfile_derivatives hΨ hs
    (-((m+2:ℕ):ℝ)/2-(j:ℝ)) n
  refine ⟨H*P,mul_nonneg hH hP,?_⟩
  intro B hB C D Λ hC hD hΛ hDΛ hb e ε
  refine ⟨contDiff_const.mul (PlanarFalconer.radialStationaryProfile_contDiff hΨ hs _),
    tsupport_mul_subset_right.trans (PlanarFalconer.radialStationaryProfile_tsupport hs _),?_⟩
  intro t ht s
  change ‖iteratedDeriv t (fun s =>
    (((Λ^(-((m+2:ℕ):ℝ)/2):ℝ):ℂ)*signedStationaryCoefficient m j Λ B e ε)*
      PlanarFalconer.radialStationaryProfile Ψ _ s) s‖ ≤ _
  rw [iteratedDeriv_const_mul_field,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hΛ _)]
  calc
    _ ≤ (Λ^(-((m+2:ℕ):ℝ)/2)*(H*C))*P := mul_le_mul
      (mul_le_mul_of_nonneg_left (hcoeff B hB C D Λ hC hD hΛ hDΛ hb e ε)
        (Real.rpow_nonneg hΛ.le _)) (hprofile t ht s) (norm_nonneg _)
      (mul_nonneg (Real.rpow_nonneg hΛ.le _) (mul_nonneg hH hC))
    _ = _ := by ring
theorem singleSignedRadial_noncomparable (m j n : ℕ) {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (B : Space (m+3) → ℂ), ContDiff ℝ ∞ B →
      ∀ C D R large small t : ℝ, 0 ≤ C → 1 ≤ D → 0 < R → 0 < large →
      2*small ≤ large → |t| ≤ small → D^2 ≤ R*large →
      (∀ k ≤ 2*j, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ k B w‖ ≤ C*D^k) →
      ∀ (e : Sphere (m+3)) (ε : Bool),
      ‖PlanarFalconer.radialPhaseIntegral
        (singleSignedRadialCoefficient m j Ψ B e (R*large) ε)
        (R*(stationarySign ε*large+t))‖ ≤
        H*C*(R*large)^(-((m+2:ℕ):ℝ)/2)/(R*large/2)^n := by
  obtain ⟨H,hH,hder⟩ := singleSignedRadial_derivatives m j n hΨ hs
  refine ⟨H*(15/4),by positivity,?_⟩
  intro B hB C D R large small t hC hD hR hl hsep ht hDΛ hb e ε
  obtain ⟨ha,hsa,hba⟩ := hder B hB C D (R*large) hC hD (mul_pos hR hl) hDΛ hb e ε
  have hfreq : R*large/2 ≤ |R*(stationarySign ε*large+t)| := by
    rw [abs_mul,abs_of_pos hR]
    have hx := mul_le_mul_of_nonneg_left
      (PlanarFalconer.noncomparable_radial_frequency hsep ht (stationarySign_cases ε)) hR.le
    linarith
  have hpos : 0 < R*large/2 := by positivity
  have hne : R*(stationarySign ε*large+t) ≠ 0 := abs_pos.mp (hpos.trans_le hfreq)
  have h := PlanarFalconer.radialPhaseIntegral_nonzero ha hsa (by norm_num) hne n (hba n le_rfl)
  apply h.trans
  have he : H*C*(R*large)^(-((m+2:ℕ):ℝ)/2)*((4:ℝ)-1/4) =
      (H*(15/4))*C*(R*large)^(-((m+2:ℕ):ℝ)/2) := by ring
  rw [he]
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos hpos n)
    (pow_le_pow_left₀ hpos.le hfreq n)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem stationarySphereApprox_pole_sum (m J : ℕ) {Λ : ℝ} (hΛ : 0 < Λ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3)) :
    stationarySphereApprox m J Λ B e =
      ∑ ε : Bool, ∑ j ∈ Finset.range J, stationaryPoleTerm m j Λ B e ε := by
  rw [stationarySphereApprox_signed m J hΛ]
  simp only [Fintype.sum_bool,stationaryPoleTerm,stationarySign,Bool.false_eq_true,
    ite_true,ite_false,neg_one_mul,one_mul,Finset.mul_sum,mul_add]
  ring_nf
theorem stationaryPoleTerm_radial_product (m j k : ℕ) (Ψ : ℝ → ℝ)
    (B G : Space (m+3) → ℂ) (e f : Sphere (m+3))
    {R d₁ d₂ s : ℝ} (hR : 0 < R) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hs : 0 < s)
    (ε η : Bool) :
    (Ψ s:ℂ)*stationaryPoleTerm m j (R*s*d₁) B e ε*
      stationaryPoleTerm m k (R*s*d₂) G f η =
    stationaryPhase ((R*(stationarySign ε*d₁+stationarySign η*d₂))*s)*
      signedRadialCoefficient m j k Ψ B G e f R d₁ d₂ ε η s := by
  let p : ℝ := ((m+2:ℕ):ℝ)/2
  have hpow (d : ℝ) (hd : 0 < d) : (R*s*d)^(-p) = (R*d)^(-p)*s^(-p) := by
    rw [show R*s*d = (R*d)*s by ring,Real.mul_rpow (mul_pos hR hd).le hs.le]
  have hpowers : s^(-p)*(s^j)⁻¹*s^(-p)*(s^k)⁻¹ =
      s^(-((m+2:ℕ):ℝ)-(j:ℝ)-(k:ℝ)) := by
    rw [← Real.rpow_natCast s j,← Real.rpow_neg hs.le,
      ← Real.rpow_natCast s k,← Real.rpow_neg hs.le,
      ← Real.rpow_add hs,← Real.rpow_add hs,← Real.rpow_add hs]
    congr 1
    dsimp [p]
    ring
  have hphase : stationaryPhase (stationarySign ε*(R*s*d₁))*
      stationaryPhase (stationarySign η*(R*s*d₂)) =
      stationaryPhase ((R*(stationarySign ε*d₁+stationarySign η*d₂))*s) := by
    rw [stationaryPhase_mul]
    congr 1
    ring
  simp only [stationaryPoleTerm,neg_div]
  change (Ψ s:ℂ)*
    ((((R*s*d₁)^(-p):ℝ):ℂ)*stationaryPhase (stationarySign ε*(R*s*d₁))*
      signedStationaryCoefficient m j (R*s*d₁) B e ε)*
    ((((R*s*d₂)^(-p):ℝ):ℂ)*stationaryPhase (stationarySign η*(R*s*d₂))*
      signedStationaryCoefficient m k (R*s*d₂) G f η) = _
  rw [hpow d₁ hd₁,hpow d₂ hd₂,
    signedStationaryCoefficient_scale,signedStationaryCoefficient_scale]
  have halgebra : (Ψ s:ℂ)*
      ((((R*d₁)^(-p)*s^(-p):ℝ):ℂ)*stationaryPhase (stationarySign ε*(R*s*d₁))*
        (((s^j)⁻¹:ℝ)*signedStationaryCoefficient m j (R*d₁) B e ε))*
      ((((R*d₂)^(-p)*s^(-p):ℝ):ℂ)*stationaryPhase (stationarySign η*(R*s*d₂))*
        (((s^k)⁻¹:ℝ)*signedStationaryCoefficient m k (R*d₂) G f η)) =
      (stationaryPhase (stationarySign ε*(R*s*d₁))*
        stationaryPhase (stationarySign η*(R*s*d₂)))*
      (((R*d₁)^(-p)*(R*d₂)^(-p):ℝ):ℂ)*
      (signedStationaryCoefficient m j (R*d₁) B e ε*
        signedStationaryCoefficient m k (R*d₂) G f η)*
      ((Ψ s*(s^(-p)*(s^j)⁻¹*s^(-p)*(s^k)⁻¹):ℝ):ℂ) := by
    push_cast
    ring
  rw [halgebra,hphase,hpowers]
  dsimp only [signedRadialCoefficient,PlanarFalconer.radialStationaryProfile,p]
  push_cast
  ring_nf
theorem stationarySphereApprox_radial_sum (m J : ℕ) (Ψ : ℝ → ℝ)
    (hsupp : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    (B G : Space (m+3) → ℂ) (e f : Sphere (m+3))
    {R d₁ d₂ : ℝ} (hR : 0 < R) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (s : ℝ) :
    (Ψ s:ℂ)*stationarySphereApprox m J (R*s*d₁) B e*
      stationarySphereApprox m J (R*s*d₂) G f =
    ∑ ε : Bool, ∑ j ∈ Finset.range J, ∑ η : Bool, ∑ k ∈ Finset.range J,
      stationaryPhase ((R*(stationarySign ε*d₁+stationarySign η*d₂))*s)*
        signedRadialCoefficient m j k Ψ B G e f R d₁ d₂ ε η s := by
  by_cases hs : 0 < s
  · rw [stationarySphereApprox_pole_sum m J (mul_pos (mul_pos hR hs) hd₁),
      stationarySphereApprox_pole_sum m J (mul_pos (mul_pos hR hs) hd₂)]
    conv_lhs => lhs; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ε _
    conv_lhs => lhs; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro η _
    apply Finset.sum_congr rfl
    intro k _
    exact stationaryPoleTerm_radial_product m j k Ψ B G e f hR hd₁ hd₂ hs ε η
  · have hz : Ψ s = 0 := by
      by_contra hn
      have hp := (hsupp s hn).1
      linarith
    simp only [hz,Complex.ofReal_zero,zero_mul,signedRadialCoefficient,
      PlanarFalconer.radialStationaryProfile,mul_zero,Complex.ofReal_zero,
      Finset.sum_const_zero]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem singleStationaryPole_radial (m j : ℕ) (Ψ : ℝ → ℝ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3))
    {R d s : ℝ} (hR : 0 < R) (hd : 0 < d) (hs : 0 < s) (t : ℝ) (ε : Bool) :
    (Ψ s:ℂ)*stationaryPoleTerm m j (R*s*d) B e ε*stationaryPhase (R*s*t) =
      stationaryPhase ((R*(stationarySign ε*d+t))*s)*
        singleSignedRadialCoefficient m j Ψ B e (R*d) ε s := by
  let p : ℝ := ((m+2:ℕ):ℝ)/2
  have hpow : (R*s*d)^(-p) = (R*d)^(-p)*s^(-p) := by
    rw [show R*s*d = (R*d)*s by ring,Real.mul_rpow (mul_pos hR hd).le hs.le]
  have hpowers : s^(-p)*(s^j)⁻¹ = s^(-p-(j:ℝ)) := by
    rw [← Real.rpow_natCast s j,← Real.rpow_neg hs.le,← Real.rpow_add hs]
    congr 1
  have hphase : stationaryPhase (stationarySign ε*(R*s*d))*stationaryPhase (R*s*t) =
      stationaryPhase ((R*(stationarySign ε*d+t))*s) := by
    rw [stationaryPhase_mul]
    congr 1
    ring
  simp only [stationaryPoleTerm,neg_div]
  change (Ψ s:ℂ)*((((R*s*d)^(-p):ℝ):ℂ)*
    stationaryPhase (stationarySign ε*(R*s*d))*signedStationaryCoefficient m j (R*s*d) B e ε)*
    stationaryPhase (R*s*t) = _
  rw [hpow,signedStationaryCoefficient_scale]
  have halgebra : (Ψ s:ℂ)*((((R*d)^(-p)*s^(-p):ℝ):ℂ)*
      stationaryPhase (stationarySign ε*(R*s*d))*
      (((s^j)⁻¹:ℝ)*signedStationaryCoefficient m j (R*d) B e ε))*stationaryPhase (R*s*t) =
      (stationaryPhase (stationarySign ε*(R*s*d))*stationaryPhase (R*s*t))*
        ((R*d)^(-p):ℝ)*signedStationaryCoefficient m j (R*d) B e ε*
        ((Ψ s*(s^(-p)*(s^j)⁻¹):ℝ):ℂ) := by
    push_cast
    ring
  rw [halgebra,hphase,hpowers]
  dsimp only [singleSignedRadialCoefficient,PlanarFalconer.radialStationaryProfile,p]
  push_cast
  ring_nf
theorem singleSignedRadial_integrable {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    (m j : ℕ) (B : Space (m+3) → ℂ) (e : Sphere (m+3)) (Λ ξ : ℝ) (ε : Bool) :
    Integrable (fun s : ℝ => stationaryPhase (ξ*s)*
      singleSignedRadialCoefficient m j Ψ B e Λ ε s) := by
  have hc : HasCompactSupport
      (PlanarFalconer.radialStationaryProfile Ψ (-((m+2:ℕ):ℝ)/2-(j:ℝ))) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure
      (PlanarFalconer.radialStationaryProfile_tsupport hs _)
  have hcont : Continuous (singleSignedRadialCoefficient m j Ψ B e Λ ε) :=
    continuous_const.mul (PlanarFalconer.radialStationaryProfile_contDiff hΨ hs _).continuous
  exact ((by unfold stationaryPhase; fun_prop :
    Continuous (fun s : ℝ => stationaryPhase (ξ*s))).mul hcont).integrable_of_hasCompactSupport
      hc.mul_left.mul_left
theorem single_sphere_radial_integral {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hsupp : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    (m J : ℕ) (B : Space (m+3) → ℂ) (e : Sphere (m+3))
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (t : ℝ) :
    R⁻¹ • (∫ r : ℝ, (Ψ (r/R):ℂ)*stationarySphereApprox m J (r*d) B e*
      stationaryPhase (r*t)) =
    ∑ ε : Bool, ∑ j ∈ Finset.range J,
      PlanarFalconer.radialPhaseIntegral (singleSignedRadialCoefficient m j Ψ B e (R*d) ε)
        (R*(stationarySign ε*d+t)) := by
  let H := fun (ε : Bool) (j : ℕ) (s : ℝ) =>
    stationaryPhase ((R*(stationarySign ε*d+t))*s)*
      singleSignedRadialCoefficient m j Ψ B e (R*d) ε s
  have hi (ε : Bool) (j : ℕ) : Integrable (H ε j) :=
    singleSignedRadial_integrable hΨ hsupp m j B e (R*d) _ ε
  have he (s : ℝ) : (Ψ s:ℂ)*stationarySphereApprox m J (R*s*d) B e*
      stationaryPhase (R*s*t) = ∑ ε : Bool, ∑ j ∈ Finset.range J, H ε j s := by
    by_cases hs : 0 < s
    · rw [stationarySphereApprox_pole_sum m J (mul_pos (mul_pos hR hs) hd)]
      conv_lhs => lhs; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ε _
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      exact singleStationaryPole_radial m j Ψ B e hR hd hs t ε
    · have hz : Ψ s = 0 := by
        by_contra hn
        have hsp := (hsupp s hn).1
        linarith
      simp only [hz,Complex.ofReal_zero,zero_mul,H,singleSignedRadialCoefficient,
        PlanarFalconer.radialStationaryProfile,mul_zero,Finset.sum_const_zero]
  calc
    _ = ∫ s : ℝ, (Ψ s:ℂ)*stationarySphereApprox m J (R*s*d) B e*stationaryPhase (R*s*t) := by
      have h := Measure.integral_comp_mul_left
        (fun r : ℝ => (Ψ (r/R):ℂ)*stationarySphereApprox m J (r*d) B e*stationaryPhase (r*t)) R
      simpa only [mul_div_cancel_left₀ _ hR.ne',abs_of_pos hR,
        abs_of_pos (inv_pos.mpr hR)] using h.symm
    _ = ∫ s : ℝ, ∑ ε : Bool, ∑ j ∈ Finset.range J, H ε j s := by simp_rw [he]
    _ = _ := by
      rw [integral_finsetSum _ (fun ε _ => integrable_finsetSum _ (fun j _ => hi ε j))]
      apply Finset.sum_congr rfl
      intro ε _
      rw [integral_finsetSum _ (fun j _ => hi ε j)]
      apply Finset.sum_congr rfl
      intro j _
      apply integral_congr_ae
      filter_upwards with s
      dsimp [H,stationaryPhase,PlanarFalconer.radialPhaseIntegral]
      congr 2
      push_cast
      ring
theorem single_sphere_radial_bound {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    (m J q : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (B : Space (m+3) → ℂ), ContDiff ℝ ∞ B →
      ∀ C D R large small t : ℝ, 0 ≤ C → 1 ≤ D → 0 < R → 0 < large →
      2*small ≤ large → |t| ≤ small → D^2 ≤ R*large →
      (∀ k ≤ 2*J, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ k B w‖ ≤ C*D^k) →
      ∀ e : Sphere (m+3),
      ‖R⁻¹ • (∫ r : ℝ, (Ψ (r/R):ℂ)*stationarySphereApprox m J (r*large) B e*
        stationaryPhase (r*t))‖ ≤
        H*C*(R*large)^(-((m+2:ℕ):ℝ)/2)/(R*large/2)^q := by
  choose H hH hbound using fun j => singleSignedRadial_noncomparable m j q hΨ hs
  let Htotal := ∑ _ε : Bool, ∑ j ∈ Finset.range J, H j
  refine ⟨Htotal,Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun j _ => hH j)),?_⟩
  intro B hB C D R large small t hC hD hR hl hsep ht hscale hb e
  rw [single_sphere_radial_integral hΨ hs m J B e hR hl t]
  calc
    _ ≤ ∑ _ε : Bool, ∑ j ∈ Finset.range J,
        H j*C*(R*large)^(-((m+2:ℕ):ℝ)/2)/(R*large/2)^q := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro ε _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j hj
      exact hbound j B hB C D R large small t hC hD hR hl hsep ht hscale
        (fun k hk => hb k (hk.trans (Nat.mul_le_mul_left 2 (Nat.le_of_lt (Finset.mem_range.mp hj))))) e ε
    _ = _ := by simp only [Htotal,Finset.sum_mul,Finset.sum_div]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
private theorem single_profile_sum {Ψ : ℝ → ℝ}
    (hsupp : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    (m J : ℕ) (B : Space (m+3) → ℂ) (e : Sphere (m+3))
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (s : ℝ) :
    (Ψ s:ℂ)*stationarySphereApprox m J (R*s*d) B e =
      ∑ ε : Bool, ∑ j ∈ Finset.range J,
        stationaryPhase ((R*(stationarySign ε*d))*s)*
          singleSignedRadialCoefficient m j Ψ B e (R*d) ε s := by
  by_cases hs : 0 < s
  · rw [stationarySphereApprox_pole_sum m J (mul_pos (mul_pos hR hs) hd),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ε _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have h := singleStationaryPole_radial m j Ψ B e hR hd hs 0 ε
    simpa only [mul_zero,add_zero,stationaryPhase,Complex.ofReal_zero,mul_zero,
      Complex.exp_zero,mul_one] using h
  · have hz : Ψ s = 0 := by
      by_contra hn
      have hp := (hsupp s hn).1
      linarith
    simp only [hz,Complex.ofReal_zero,zero_mul,singleSignedRadialCoefficient,
      PlanarFalconer.radialStationaryProfile,mul_zero,Finset.sum_const_zero]
theorem stationary_profile_regular {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    (m J : ℕ) (B : Space (m+3) → ℂ) (e : Sphere (m+3))
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) :
    Measurable (fun s => (Ψ s:ℂ)*stationarySphereApprox m J (R*s*d) B e) ∧
      Integrable (fun s => (Ψ s:ℂ)*stationarySphereApprox m J (R*s*d) B e) := by
  have he : (fun s => (Ψ s:ℂ)*stationarySphereApprox m J (R*s*d) B e) =
      fun s => ∑ ε : Bool, ∑ j ∈ Finset.range J,
        stationaryPhase ((R*(stationarySign ε*d))*s)*
          singleSignedRadialCoefficient m j Ψ B e (R*d) ε s :=
    funext (single_profile_sum hs m J B e hR hd)
  rw [he]
  constructor
  · apply Finset.measurable_sum _
    intro ε _
    apply Finset.measurable_sum _
    intro j _
    apply Continuous.measurable
    apply Continuous.mul
    · unfold stationaryPhase
      fun_prop
    · exact continuous_const.mul (PlanarFalconer.radialStationaryProfile_contDiff hΨ hs _).continuous
  · exact integrable_finsetSum _ (fun ε _ => integrable_finsetSum _ (fun j _ =>
      singleSignedRadial_integrable hΨ hs m j B e (R*d) _ ε))
private theorem radial_sphere_swap {d : ℕ} (F : ℝ → ℂ)
    (hFm : Measurable F) (hFi : Integrable F) (G : Sphere d → ℂ)
    (hG : Measurable G) {C : ℝ} (hGC : ∀ w, ‖G w‖ ≤ C)
    (T : ℝ) (e : Sphere d) :
    (∫ s : ℝ, F s*sphereOscillation (T*s) e G) =
      ∫ w : Sphere d, G w*(∫ s : ℝ,
        F s*stationaryPhase (s*(T*inner ℝ (w : Space d) (e : Space d)))) ∂sphereMeasure d := by
  let H := fun p : ℝ × Sphere d => F p.1*
    (Complex.exp (Complex.I*((T*p.1 : ℝ):ℂ)*(inner ℝ (p.2 : Space d) (e : Space d):ℂ))*G p.2)
  have hm : Measurable H := by
    apply Measurable.mul
    · exact hFm.comp measurable_fst
    · apply Measurable.mul
      · fun_prop
      · exact hG.comp measurable_snd
  have hi : Integrable H (volume.prod (sphereMeasure d)) := by
    apply ((hFi.norm.comp_fst (sphereMeasure d)).mul_const C).mono' hm.aestronglyMeasurable
    filter_upwards with p
    have hphase : ‖Complex.exp
        (Complex.I*((T*p.1 : ℝ):ℂ)*(inner ℝ (p.2 : Space d) (e : Space d):ℂ))‖ = 1 :=
      sphere_phase_norm (T*p.1) e p.2
    dsimp only [H]
    rw [norm_mul,norm_mul,hphase,one_mul]
    exact mul_le_mul_of_nonneg_left (hGC p.2) (norm_nonneg _)
  calc
    _ = ∫ s : ℝ, ∫ w : Sphere d, H (s,w) ∂sphereMeasure d := by
      simp only [sphereOscillation,H,integral_const_mul]
    _ = ∫ w : Sphere d, (∫ s : ℝ, H (s,w)) ∂sphereMeasure d :=
      integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with w
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with s
      have he : Complex.exp (Complex.I*((T*s : ℝ):ℂ)*
          (inner ℝ (w : Space d) (e : Space d):ℂ)) =
          stationaryPhase (s*(T*inner ℝ (w : Space d) (e : Space d))) := by
        unfold stationaryPhase
        congr 1
        push_cast
        ring
      dsimp only [H]
      rw [he]
      ring
theorem single_sphere_retained_bound {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    (m J q : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (B : Space (m+3) → ℂ), ContDiff ℝ ∞ B →
      ∀ C D R large small E : ℝ, 0 ≤ C → 1 ≤ D → 0 < R → 0 < large →
      0 ≤ small → 2*small ≤ large → D^2 ≤ R*large →
      (∀ k ≤ 2*J, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ k B w‖ ≤ C*D^k) →
      ∀ (e f : Sphere (m+3)) (G : Sphere (m+3) → ℂ), Measurable G →
      (∀ w, ‖G w‖ ≤ E) →
      ‖∫ s : ℝ, (Ψ s:ℂ)*stationarySphereApprox m J (R*s*large) B e*
        sphereOscillation (R*s*small) f G‖ ≤
      H*C*E*(sphereMeasure (m+3)).real univ*
        (R*large)^(-((m+2:ℕ):ℝ)/2)/(R*large/2)^q := by
  obtain ⟨H,hH,hbound⟩ := single_sphere_radial_bound hΨ hs m J q
  refine ⟨H,hH,?_⟩
  intro B hB C D R large small E hC hD hR hl hsmall hsep hscale hb e f G hG hGE
  let F := fun s => (Ψ s:ℂ)*stationarySphereApprox m J (R*s*large) B e
  have hF := stationary_profile_regular hΨ hs m J B e hR hl
  have heq : (fun s => F s*sphereOscillation (R*s*small) f G) =
      fun s => F s*sphereOscillation ((R*small)*s) f G := by
    funext s
    rw [show R*s*small = (R*small)*s by ring]
  change ‖∫ s, F s*sphereOscillation (R*s*small) f G‖ ≤ _
  rw [heq,radial_sphere_swap F hF.1 hF.2 G hG hGE (R*small) f]
  have hbphase (w : Sphere (m+3)) :
      ‖∫ s, F s*stationaryPhase (s*((R*small)*inner ℝ (w : Space (m+3)) (f : Space (m+3))))‖ ≤
        H*C*(R*large)^(-((m+2:ℕ):ℝ)/2)/(R*large/2)^q := by
    let t := small*inner ℝ (w : Space (m+3)) (f : Space (m+3))
    have ht : |t| ≤ small := by
      dsimp only [t]
      rw [abs_mul,abs_of_nonneg hsmall]
      calc
        _ ≤ small*1 := mul_le_mul_of_nonneg_left
          (by simpa only [sphere_norm,mul_one] using abs_real_inner_le_norm (w : Space (m+3)) (f : Space (m+3))) hsmall
        _ = small := mul_one _
    have h := hbound B hB C D R large small t hC hD hR hl hsep ht hscale hb e
    have hchange := Measure.integral_comp_mul_left
      (fun r : ℝ => (Ψ (r/R):ℂ)*stationarySphereApprox m J (r*large) B e*stationaryPhase (r*t)) R
    have hid : (R⁻¹ • ∫ r, (Ψ (r/R):ℂ)*stationarySphereApprox m J (r*large) B e*stationaryPhase (r*t)) =
        ∫ s, F s*stationaryPhase (s*((R*small)*inner ℝ (w : Space (m+3)) (f : Space (m+3)))) := by
      have hp : (fun s => (Ψ ((R*s)/R):ℂ)*stationarySphereApprox m J (R*s*large) B e*
          stationaryPhase ((R*s)*t)) =
          fun s => F s*stationaryPhase (s*((R*small)*inner ℝ (w : Space (m+3)) (f : Space (m+3)))) := by
        funext s
        rw [mul_div_cancel_left₀ _ hR.ne']
        dsimp only [F,t]
        rw [show R*s*(small*inner ℝ (w : Space (m+3)) (f : Space (m+3))) =
          s*((R*small)*inner ℝ (w : Space (m+3)) (f : Space (m+3))) by ring]
      simpa only [abs_of_pos hR,abs_of_pos (inv_pos.mpr hR),hp] using hchange.symm
    rwa [hid] at h
  have hfinal := norm_integral_le_of_norm_le_const (μ := sphereMeasure (m+3))
    (Filter.Eventually.of_forall fun w => (norm_mul (G w) _).le.trans
      (mul_le_mul (hGE w) (hbphase w) (norm_nonneg _)
        ((norm_nonneg (G w)).trans (hGE w))))
  apply hfinal.trans_eq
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
 theorem exists_descriptorJetSymbol_pair_budget (n K L : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (F : Finset PolicyDescriptor)
      (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
      (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2))),
      (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ Dq Dmask E A : ℝ, 0 ≤ Dq → 1 ≤ Dmask → 0 < A →
      (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ Dmask) →
      (F.card:ℝ)*B*Dmask ≤ E →
      ∀ (f : DescriptorJetSymbol n K L F Dq) (x y : Space (n+2)) (t : ℕ), t ≤ L →
      ∀ w : Sphere (n+2),
        ‖iteratedFDeriv ℝ t (f.pairAmbient Q ρ m N σ J i S A x y) w‖ ≤
          (B^K*A⁻¹)^2*(2*(E+Dq))^t := by
  obtain ⟨B,hB,hbound⟩ := exists_descriptorJetSymbol_ambient_budget n K L
  refine ⟨B,hB,?_⟩
  intro F Q ρ m N σ J i S hsep Dq Dmask E A hDq hDm hA hscale hE f x y t ht w
  have hE0 : 0 ≤ E := (by positivity : 0 ≤ (F.card:ℝ)*B*Dmask).trans hE
  have hD : 0 ≤ E+Dq := add_nonneg hE0 hDq
  have hC : 0 ≤ B^K*A⁻¹ := by positivity
  have hb (x : Space (n+2)) (j : ℕ) (hj : j ≤ t) :=
    hbound F Q ρ m N σ J i S hsep Dq Dmask E A hDq hDm hA hscale hE f x j (hj.trans ht) w
  have hc (j : ℕ) (hj : j ≤ t) :
      ‖iteratedFDeriv ℝ j (fun z => star (f.ambient Q ρ m N σ J i S A y z)) w‖ ≤
        (B^K*A⁻¹)*(E+Dq)^j := by
    have he := Complex.conjLIE.norm_iteratedFDeriv_comp_left
      (f.ambient Q ρ m N σ J i S A y) (w:Space (n+2)) j
    exact he.le.trans (hb y j hj)
  have h := iteratedFDeriv_mul_bound _ _ (f.ambient_smooth Q ρ m N σ J i S A x)
    (Complex.conjCLE.contDiff.comp (f.ambient_smooth Q ρ m N σ J i S A y))
    hC hC hD hD t (w:Space (n+2)) (hb x) hc
  have he : (fun z => f.ambient Q ρ m N σ J i S A x z *
      (Complex.conjCLE ∘ f.ambient Q ρ m N σ J i S A y) z) =
      f.pairAmbient Q ρ m N σ J i S A x y := rfl
  rw [he] at h
  simpa only [sq,two_mul] using h
 theorem exists_jetState_far_sphere_expansion
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m₀ J K L : ℕ) (hJ : 1 ≤ J) (hL : 2*J+(m₀+2)+1 ≤ L) :
    ∃ B C : ℝ, 1 ≤ B ∧ 0 ≤ C ∧ ∀ (F : Finset PolicyDescriptor)
      (Q : DyadicCube (m₀+3)) (ρ : Measure (Space (m₀+3))) (m : ℝ → ℝ)
      (N : ℕ) (σ : ℝ) (J₀ i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m₀+3))),
      (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ Dq Dmask E A : ℝ, 0 ≤ Dq → 1 ≤ Dmask → 0 < A →
      1 ≤ 2*(E+Dq) →
      (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ Dmask) →
      (F.card:ℝ)*B*Dmask ≤ E →
      ∀ (f : DescriptorJetSymbol (m₀+1) K L F Dq) (x y : Space (m₀+3))
        (e : Sphere (m₀+3)) (Λ : ℝ), 1 ≤ Λ →
      ‖sphereOscillation Λ e (fun w => f.value Q ρ m N σ J₀ i S A x w*
            star (f.value Q ρ m N σ J₀ i S A y w))-
          stationarySphereApprox m₀ J Λ (f.pairAmbient Q ρ m N σ J₀ i S A x y) e‖ ≤
        C*Λ^(-(J:ℝ)-((m₀+2:ℕ):ℝ)/2)*(B^K*A⁻¹)^2*
          (2*(E+Dq))^(2*J+(m₀+2)+1) := by
  obtain ⟨B,hB,hbound⟩ := exists_descriptorJetSymbol_pair_budget (m₀+1) K L
  obtain ⟨C,hC,hstationary⟩ := sphere_stationary_expansion_unscaled hgnomonic hquadratic m₀ J hJ
  refine ⟨B,C,hB,hC,?_⟩
  intro F Q ρ m N σ J₀ i S hsep Dq Dmask E A hDq hDm hA hD hscale hE f x y e Λ hΛ
  have hb (j : ℕ) (hj : j ≤ 2*J+(m₀+2)+1) (w : Sphere (m₀+3)) :=
    hbound F Q ρ m N σ J₀ i S hsep Dq Dmask E A hDq hDm hA hscale hE f x y j (hj.trans hL) w
  have h := hstationary e (f.pairAmbient Q ρ m N σ J₀ i S A x y)
    (f.pairAmbient_smooth Q ρ m N σ J₀ i S A x y) ((B^K*A⁻¹)^2) (2*(E+Dq))
    (sq_nonneg _) hD hb Λ hΛ
  simpa only [DescriptorJetSymbol.pairAmbient_sphere] using h
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
theorem sphereOscillation_frequency_measurable {d : ℕ} (e : Sphere d)
    (B : Sphere d → ℂ) (hB : Measurable B) :
    Measurable (fun r : ℝ => sphereOscillation r e B) := by
  have h : Measurable (fun z : ℝ × Sphere d =>
      Complex.exp (Complex.I*(z.1:ℂ)*
        (inner ℝ (z.2:Space d) (e:Space d):ℂ))*B z.2) := by
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable
theorem stationarySphereApprox_frequency_measurable (m J : ℕ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3)) :
    Measurable (fun r : ℝ => stationarySphereApprox m J r B e) := by
  unfold stationarySphereApprox directStationarySum
  fun_prop
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
theorem stationary_sphere_remainder_scale (m J : ℕ) {R D Λ κ : ℝ}
    (hR : 1 ≤ R) (hD : 0 ≤ D) (hΛ : 1 ≤ Λ) (hupper : D ≤ R^2)
    (hratio : D^2/Λ ≤ R^(-κ)) :
    Λ^(-(J:ℝ)-((m+2:ℕ):ℝ)/2)*D^(2*J+(m+2)+1) ≤
      R^(-κ*(J:ℝ)+2*(m+3)) := by
  have hp : 0 < Λ := zero_lt_one.trans_le hΛ
  have hs := stationary_remainder_scale J (m+1) hR hD hp hupper hratio
  have hd : Λ^(-((m+2:ℕ):ℝ)/2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hΛ
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
  have hJpow : Λ^(-(J:ℝ)) = (Λ⁻¹)^J := by
    rw [Real.rpow_neg hp.le, Real.rpow_natCast, inv_pow]
  have he : Λ^(-(J:ℝ)-((m+2:ℕ):ℝ)/2)*D^(2*J+(m+2)+1) =
      Λ^(-((m+2:ℕ):ℝ)/2)*((Λ⁻¹)^J*D^(2*J+(m+1)+2)) := by
    rw [show -(J:ℝ)-((m+2:ℕ):ℝ)/2 = -(J:ℝ)+(-((m+2:ℕ):ℝ)/2) by ring,
      Real.rpow_add hp, hJpow,
      show 2*J+(m+2)+1 = 2*J+(m+1)+2 by omega]
    ring
  rw [he]
  have hexp : -κ*(J:ℝ)+2*(((m+1:ℕ):ℝ)+2) = -κ*(J:ℝ)+2*((m:ℝ)+3) := by
    push_cast
    ring
  rw [hexp] at hs
  exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans (by simpa only [one_mul] using hs)
theorem exists_jetState_far_sphere_power
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m J K L : ℕ) (hJ : 1 ≤ J) (hL : 2*J+(m+2)+1 ≤ L) :
    ∃ B C : ℝ, 1 ≤ B ∧ 0 ≤ C ∧ ∀ (F : Finset PolicyDescriptor)
      (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
      (N : ℕ) (σ : ℝ) (J₀ i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3))),
      (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ Dq Dmask E A : ℝ, 0 ≤ Dq → 1 ≤ Dmask → 0 < A →
      1 ≤ 2*(E+Dq) → (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ Dmask) →
      (F.card:ℝ)*B*Dmask ≤ E →
      ∀ (f : DescriptorJetSymbol (m+1) K L F Dq) (x y : Space (m+3))
        (e : Sphere (m+3)) (R Λ κ : ℝ), 1 ≤ R → 1 ≤ Λ →
      2*(E+Dq) ≤ R^2 → (2*(E+Dq))^2/Λ ≤ R^(-κ) →
      ‖sphereOscillation Λ e (fun w => f.value Q ρ profile N σ J₀ i S A x w*
            star (f.value Q ρ profile N σ J₀ i S A y w))-
          stationarySphereApprox m J Λ (f.pairAmbient Q ρ profile N σ J₀ i S A x y) e‖ ≤
        C*(B^K*A⁻¹)^2*R^(-κ*(J:ℝ)+2*(m+3)) := by
  obtain ⟨B,C,hB,hC,h⟩ := exists_jetState_far_sphere_expansion hgnomonic hquadratic m J K L hJ hL
  refine ⟨B,C,hB,hC,?_⟩
  intro F Q ρ profile N σ J₀ i S hsep Dq Dmask E A hDq hDm hA hD hscale hE
    f x y e R Λ κ hR hΛ hupper hratio
  have hraw := h F Q ρ profile N σ J₀ i S hsep Dq Dmask E A hDq hDm hA hD hscale hE
    f x y e Λ hΛ
  have hsmall := stationary_sphere_remainder_scale m J hR (zero_le_one.trans hD)
    hΛ hupper hratio
  apply hraw.trans
  calc
    _ = C*(B^K*A⁻¹)^2*(Λ^(-(J:ℝ)-((m+2:ℕ):ℝ)/2)*(2*(E+Dq))^(2*J+(m+2)+1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (mul_nonneg hC (sq_nonneg _))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem noncomparable_leading_decay_mono (m q : ℕ) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) :
    y^(-((m+2:ℕ):ℝ)/2)/(y/2)^q ≤ x^(-((m+2:ℕ):ℝ)/2)/(x/2)^q := by
  have hy : 0 < y := hx.trans_le hxy
  have hp : -((m+2:ℕ):ℝ)/2 ≤ 0 := by
    have hn : 0 ≤ ((m+2:ℕ):ℝ) := Nat.cast_nonneg _
    linarith
  calc
    _ ≤ x^(-((m+2:ℕ):ℝ)/2)/(y/2)^q := div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hx hxy hp) (pow_nonneg (by positivity) _)
    _ ≤ _ := div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _)
      (pow_pos (by positivity) _) (pow_le_pow_left₀ (by positivity) (by linarith) _)
theorem exists_noncomparable_sphere_kernel
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m J q : ℕ) (hJ : 1 ≤ J) {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ s, 0 ≤ Ψ s)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ s, Ψ s ≤ W) :
    ∃ H S : ℝ, 0 ≤ H ∧ 0 ≤ S ∧
      ∀ (B : Space (m+3) → ℂ), ContDiff ℝ ∞ B →
      ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ k ≤ 2*J+(m+2)+1, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ k B w‖ ≤ C*D^k) →
      ∀ (G : Sphere (m+3) → ℂ), Measurable G →
      ∀ E : ℝ, 0 ≤ E → (∀ w, ‖G w‖ ≤ E) →
      ∀ (e f : Sphere (m+3)) (v large small base κ : ℝ),
      0 < large → 0 ≤ small → 2*small ≤ large → 1 ≤ base →
      D^2 ≤ (2:ℝ)^v*large → D ≤ base^2 →
      (∀ r, Ψ (r/(2:ℝ)^v) ≠ 0 →
        1 ≤ r*large ∧ D^2/(r*large) ≤ base^(-κ)) →
      let ε := S*C*base^(-κ*(J:ℝ)+2*(m+3))
      ‖((2:ℝ)^v)⁻¹ • (∫ r : ℝ, (Ψ (r/(2:ℝ)^v):ℂ)*
        sphereOscillation (r*large) e (fun w => B w)*sphereOscillation (r*small) f G)‖ ≤
        H*C*E*(sphereMeasure (m+3)).real univ*
          ((2:ℝ)^v*large)^(-((m+2:ℕ):ℝ)/2)/((2:ℝ)^v*large/2)^q +
        4*W*(ε*(2*(max C E*(sphereMeasure (m+3)).real univ)+ε)) := by
  obtain ⟨H,hH,hleading⟩ := single_sphere_retained_bound hΨ hs m J q
  obtain ⟨S,hS,hstationary⟩ := sphere_stationary_expansion_unscaled hgnomonic hquadratic m J hJ
  refine ⟨H,S,hH,hS,?_⟩
  intro B hB C D hC hD hb G hG E hE hGE e f v large small base κ
    hl hsmall hsep hbase hlead hDbase hregime
  let ε := S*C*base^(-κ*(J:ℝ)+2*(m+3))
  let A₀ := fun r => sphereOscillation (r*large) e (fun w => B w)
  let B₀ := fun r => sphereOscillation (r*small) f G
  let A₁ := fun r => stationarySphereApprox m J (r*large) B e
  let C₀ := max C E*(sphereMeasure (m+3)).real univ
  have hC₀ : 0 ≤ C₀ := mul_nonneg (hC.trans (le_max_left _ _)) measureReal_nonneg
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hBm : Measurable (fun w : Sphere (m+3) => B w) :=
    hB.continuous.measurable.comp continuous_subtype_val.measurable
  have hmA : Measurable A₀ := (sphereOscillation_frequency_measurable e _ hBm).comp (by fun_prop)
  have hmB : Measurable B₀ := (sphereOscillation_frequency_measurable f G hG).comp (by fun_prop)
  have hmA₁ : Measurable A₁ := (stationarySphereApprox_frequency_measurable m J B e).comp (by fun_prop)
  have hBbound (w : Sphere (m+3)) : ‖B w‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_zero,pow_zero,mul_one] using hb 0 (by omega) w
  have hAbound (r : ℝ) : ‖A₀ r‖ ≤ C₀ :=
    (sphereOscillation_norm_le_of_bound _ _ _ hBbound).trans
      (mul_le_mul_of_nonneg_right (le_max_left C E) measureReal_nonneg)
  have hB₀bound (r : ℝ) : ‖B₀ r‖ ≤ C₀ :=
    (sphereOscillation_norm_le_of_bound _ _ _ hGE).trans
      (mul_le_mul_of_nonneg_right (le_max_right C E) measureReal_nonneg)
  have herror (r : ℝ) (hr : Ψ (r/(2:ℝ)^v) ≠ 0) : ‖A₀ r-A₁ r‖ ≤ ε := by
    obtain ⟨hΛ,hscale⟩ := hregime r hr
    have hraw := hstationary e B hB C D hC hD hb (r*large) hΛ
    have hp := stationary_sphere_remainder_scale m J hbase (zero_le_one.trans hD) hΛ hDbase hscale
    apply hraw.trans
    calc
      _ = (S*C)*((r*large)^(-(J:ℝ)-((m+2:ℕ):ℝ)/2)*D^(2*J+(m+2)+1)) := by ring
      _ ≤ ε := mul_le_mul_of_nonneg_left hp (mul_nonneg hS hC)
  have hreplace := PlanarFalconer.angular_radial_product_replacement v hΨ.continuous.measurable
    hpos hs hW hΨW A₀ B₀ A₁ B₀ hmA hmB hmA₁ hmB hC₀ hε hAbound hB₀bound
    herror (fun r _ => by simpa using hε)
  have hleadBound := hleading B hB C D ((2:ℝ)^v) large small E hC hD
    (Real.rpow_pos_of_pos (by norm_num) _) hl hsmall hsep hlead
    (fun k hk => hb k (by omega)) e f G hG hGE
  have hscale : ((2:ℝ)^v)⁻¹ •
      (∫ r : ℝ, Ψ (r/(2:ℝ)^v) • (A₁ r*B₀ r)) =
      ∫ s : ℝ, (Ψ s:ℂ)*stationarySphereApprox m J ((2:ℝ)^v*s*large) B e*
        sphereOscillation ((2:ℝ)^v*s*small) f G := by
    have h := Measure.integral_comp_mul_left
      (fun r : ℝ => Ψ (r/(2:ℝ)^v) • (A₁ r*B₀ r)) ((2:ℝ)^v)
    have hR : 0 < (2:ℝ)^v := Real.rpow_pos_of_pos (by norm_num) _
    simpa only [mul_div_cancel_left₀ _ hR.ne',abs_of_pos hR,
      abs_of_pos (inv_pos.mpr hR),A₁,B₀,Complex.real_smul,mul_assoc] using h.symm
  have hsum : ‖((2:ℝ)^v)⁻¹ • (∫ r : ℝ, Ψ (r/(2:ℝ)^v) • (A₀ r*B₀ r))‖ ≤
      ‖((2:ℝ)^v)⁻¹ • (∫ r : ℝ, Ψ (r/(2:ℝ)^v) • (A₁ r*B₀ r))‖ +
        4*W*(ε*(2*C₀+ε)) := by
    let X := ((2:ℝ)^v)⁻¹ • (∫ r : ℝ, Ψ (r/(2:ℝ)^v) • (A₀ r*B₀ r))
    let Y := ((2:ℝ)^v)⁻¹ • (∫ r : ℝ, Ψ (r/(2:ℝ)^v) • (A₁ r*B₀ r))
    have htriangle : ‖X‖ ≤ ‖Y‖+‖X-Y‖ := by
      calc
        _ = ‖Y+(X-Y)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    exact htriangle.trans (add_le_add le_rfl hreplace)
  rw [hscale] at hsum
  have htotal := hsum.trans (add_le_add hleadBound le_rfl)
  simpa only [A₀,B₀,Complex.real_smul,mul_assoc,ε,C₀] using htotal
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
theorem exists_jetState_noncomparable_full_kernel
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m K L J q : ℕ) (hJ : 1 ≤ J) (hJL : 2*J+(m+2)+1 ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ s, 0 ≤ Ψ s)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ s, Ψ s ≤ W) :
    ∃ B H S : ℝ, 1 ≤ B ∧ 0 ≤ H ∧ 0 ≤ S ∧
      ∀ (F G : Finset PolicyDescriptor) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
        (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J₀ i : ℕ)
        (T : PolicyDescriptor → Finset (Sphere (m+3))),
      (∀ b ∈ F, ∀ w ∈ T b, ∀ z ∈ T b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      (∀ b ∈ G, ∀ w ∈ T b, ∀ z ∈ T b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ Dq Dmask E A A' : ℝ, 0 ≤ Dq → 1 ≤ Dmask → 0 < A → 0 < A' →
      1 ≤ 2*(E+Dq) → (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ Dmask) →
      (F.card:ℝ)*B*Dmask ≤ E →
      ∀ (f : DescriptorJetSymbol (m+1) K L F Dq) (g : DescriptorJetSymbol (m+1) K L G Dq)
        (x x' y y' : Space (m+3)) (e e' : Sphere (m+3))
        (v large small base κ : ℝ),
      0 < large → 0 ≤ small → 2*small ≤ large → 1 ≤ base →
      (2*(E+Dq))^2 ≤ (2:ℝ)^v*large → 2*(E+Dq) ≤ base^2 →
      (∀ r, Ψ (r/(2:ℝ)^v) ≠ 0 →
        1 ≤ r*large ∧ (2*(E+Dq))^2/(r*large) ≤ base^(-κ)) →
      let C₁ := (B^K*A⁻¹)^2
      let C₂ := ((descriptorJetBound (m+3) K)^K*A'⁻¹)^2
      let ε := S*C₁*base^(-κ*(J:ℝ)+2*(m+3))
      ‖((2:ℝ)^v)⁻¹ • (∫ r : ℝ, (Ψ (r/(2:ℝ)^v):ℂ)*
        sphereOscillation (r*large) e (fun w => f.value Q ρ profile N σ J₀ i T A x w*
          star (f.value Q ρ profile N σ J₀ i T A x' w))*
        sphereOscillation (r*small) e' (fun w => g.value Q ρ profile N σ J₀ i T A' y w*
          star (g.value Q ρ profile N σ J₀ i T A' y' w)))‖ ≤
        H*C₁*C₂*(sphereMeasure (m+3)).real univ*
          ((2:ℝ)^v*large)^(-((m+2:ℕ):ℝ)/2)/((2:ℝ)^v*large/2)^q +
        4*W*(ε*(2*(max C₁ C₂*(sphereMeasure (m+3)).real univ)+ε)) := by
  obtain ⟨B,hB,hbudget⟩ := exists_descriptorJetSymbol_pair_budget (m+1) K L
  obtain ⟨H,S,hH,hS,hkernel⟩ := exists_noncomparable_sphere_kernel
    hgnomonic hquadratic m J q hJ hΨ hpos hs hW hΨW
  refine ⟨B,H,S,hB,hH,hS,?_⟩
  intro F G Q ρ profile N σ J₀ i T hF hG Dq Dmask E A A' hDq hDm hA hA' hD
    hscale hE f g x x' y y' e e' v large small base κ hl hsmall hsep hbase hlead hDbase hregime
  have hder (k : ℕ) (hk : k ≤ 2*J+(m+2)+1) (w : Sphere (m+3)) :=
    hbudget F Q ρ profile N σ J₀ i T hF Dq Dmask E A hDq hDm hA hscale hE f x x' k
      (hk.trans hJL) w
  have hsmallBound (w : Sphere (m+3)) :
      ‖g.pairAmbient Q ρ profile N σ J₀ i T A' y y' w‖ ≤
        ((descriptorJetBound (m+3) K)^K*A'⁻¹)^2 := by
    rw [g.pairAmbient_sphere,norm_mul,norm_star,pow_two]
    exact mul_le_mul (g.value_norm_le Q ρ profile N σ J₀ i T hG hA' y w)
      (g.value_norm_le Q ρ profile N σ J₀ i T hG hA' y' w) (norm_nonneg _)
      (mul_nonneg (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _)
        (inv_nonneg.mpr hA'.le))
  have h := hkernel (f.pairAmbient Q ρ profile N σ J₀ i T A x x')
    (f.pairAmbient_smooth Q ρ profile N σ J₀ i T A x x') _ _ (sq_nonneg _) hD hder
    (fun w => g.pairAmbient Q ρ profile N σ J₀ i T A' y y' w)
    ((g.pairAmbient_smooth Q ρ profile N σ J₀ i T A' y y').continuous.measurable.comp
      continuous_subtype_val.measurable) _ (sq_nonneg _) hsmallBound
    e e' v large small base κ hl hsmall hsep hbase hlead hDbase hregime
  simpa only [DescriptorJetSymbol.pairAmbient_sphere] using h
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem noncomparable_leading_decay_eq (m q : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) :
    Λ^(-((m+2:ℕ):ℝ)/2)/(Λ/2)^q =
      (2:ℝ)^q*Λ^(-((m+2:ℕ):ℝ)/2-(q:ℝ)) := by
  rw [show -((m+2:ℕ):ℝ)/2-(q:ℝ) =
    -((m+2:ℕ):ℝ)/2+(-(q:ℝ)) by ring,
    Real.rpow_add hΛ, Real.rpow_neg hΛ.le, Real.rpow_natCast, div_pow]
  field_simp
theorem noncomparable_leading_scale (m q : ℕ) {R Λ κ : ℝ}
    (hR : 0 < R) (hΛ : R^κ ≤ Λ) :
    Λ^(-((m+2:ℕ):ℝ)/2)/(Λ/2)^q ≤
      (2:ℝ)^q*R^(-κ*(((m+2:ℕ):ℝ)/2+(q:ℝ))) := by
  have hp : 0 < R^κ := Real.rpow_pos_of_pos hR _
  have h := noncomparable_leading_decay_mono m q hp hΛ
  rw [noncomparable_leading_decay_eq m q hp] at h
  apply h.trans_eq
  congr 1
  rw [← Real.rpow_mul hR.le]
  congr 1
  ring
theorem noncomparable_stationary_error_scale {R exponent loss W S C M : ℝ}
    (hR : 1 ≤ R) (hloss : 0 ≤ loss) (hexponent : exponent ≤ -loss)
    (hW : 0 ≤ W) (hS : 0 ≤ S) (hC : 0 ≤ C) (hM : 0 ≤ M) :
    4*W*((S*C*R^exponent)*(2*M+S*C*R^exponent)) ≤
      (4*W*S*C*(2*M+S*C))*R^(-loss) := by
  have hpow : R^exponent ≤ R^(-loss) := Real.rpow_le_rpow_of_exponent_le hR hexponent
  have hunit : R^(-loss) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hR (neg_nonpos.mpr hloss)
  have hSC : 0 ≤ S*C := mul_nonneg hS hC
  have he : S*C*R^exponent ≤ S*C*R^(-loss) :=
    mul_le_mul_of_nonneg_left hpow hSC
  have heunit : S*C*R^exponent ≤ S*C :=
    he.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hunit hSC)
  calc
    _ ≤ 4*W*((S*C*R^(-loss))*(2*M+S*C)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul he (add_le_add le_rfl heunit) (by positivity) (by positivity))
        (by positivity)
    _ = _ := by ring
theorem noncomparable_kernel_scale {m J q : ℕ} {R Λ κ loss H W S C E M : ℝ}
    (hR : 1 ≤ R) (hΛ : R^κ ≤ Λ) (hloss : 0 ≤ loss)
    (hleading : loss ≤ κ*(((m+2:ℕ):ℝ)/2+(q:ℝ)))
    (hexponent : -κ*(J:ℝ)+2*(m+3) ≤ -loss)
    (hH : 0 ≤ H) (hW : 0 ≤ W) (hS : 0 ≤ S) (hC : 0 ≤ C)
    (hE : 0 ≤ E) (hM : 0 ≤ M) :
    H*C*E*M*Λ^(-((m+2:ℕ):ℝ)/2)/(Λ/2)^q +
        4*W*((S*C*R^(-κ*(J:ℝ)+2*(m+3)))*
          (2*(max C E*M)+S*C*R^(-κ*(J:ℝ)+2*(m+3)))) ≤
      (H*C*E*M*(2:ℝ)^q + 4*W*S*C*(2*(max C E*M)+S*C))*R^(-loss) := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hc : 0 ≤ H*C*E*M := by positivity
  have hdecay := noncomparable_leading_scale m q hRpos hΛ
  have hpower : R^(-κ*(((m+2:ℕ):ℝ)/2+(q:ℝ))) ≤ R^(-loss) :=
    Real.rpow_le_rpow_of_exponent_le hR (by simpa only [neg_mul] using neg_le_neg hleading)
  have hleadingBound : H*C*E*M*Λ^(-((m+2:ℕ):ℝ)/2)/(Λ/2)^q ≤
      (H*C*E*M*(2:ℝ)^q)*R^(-loss) := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hdecay hc).trans
      (by simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hpower
        (mul_nonneg hc (pow_nonneg (by norm_num) q))))
  have herror := noncomparable_stationary_error_scale (M := max C E*M)
    hR hloss hexponent hW hS hC (mul_nonneg (hC.trans (le_max_left C E)) hM)
  calc
    _ ≤ _ := add_le_add hleadingBound herror
    _ = _ := by ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
theorem jetStateOriginalKernel_eq_volume {m K L : ℕ}
    {F G : Finset PolicyDescriptor} {Dq : ℝ}
    (f : DescriptorJetSymbol (m+1) K L F Dq)
    (g : DescriptorJetSymbol (m+1) K L G Dq)
    (w₀ : Sphere (m+3)) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
    (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (T : PolicyDescriptor → Finset (Sphere (m+3))) (Af Ag v : ℝ)
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (hpos : ∀ s, 0 ≤ Ψ s)
    (hzero : ∀ s ≤ 0, Ψ s = 0)
    (z : (Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3))) :
    jetStateOriginalKernel f g w₀ Q ρ profile N σ J i T Af Ag v Ψ z =
      ((2:ℝ)^v)⁻¹ • (∫ r : ℝ, (Ψ (r/(2:ℝ)^v):ℂ)*
        sphereOscillation (r*dist z.1.1 z.1.2) (normalizeToSphere w₀ (z.1.1-z.1.2))
          (fun w => f.value Q ρ profile N σ J i T Af z.1.1 w *
            star (f.value Q ρ profile N σ J i T Af z.1.2 w)) *
        sphereOscillation (r*dist z.2.1 z.2.2) (normalizeToSphere w₀ (z.2.1-z.2.2))
          (fun w => g.value Q ρ profile N σ J i T Ag z.2.1 w *
            star (g.value Q ρ profile N σ J i T Ag z.2.2 w))) := by
  rw [jetStateOriginalKernel,PlanarFalconer.sourceAngularShellMeasure_integral v hΨ hpos hzero]
  simp only [Complex.real_smul,mul_assoc]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff ENNReal
open PlanarFalconer (PolicyDescriptor)
theorem jetStateOriginalKernel_swap {m K L : ℕ} {F G : Finset PolicyDescriptor} {Dq : ℝ}
    (f : DescriptorJetSymbol (m+1) K L F Dq) (g : DescriptorJetSymbol (m+1) K L G Dq)
    (w₀ : Sphere (m+3)) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
    (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (T : PolicyDescriptor → Finset (Sphere (m+3))) (Af Ag v : ℝ) (Ψ : ℝ → ℝ)
    (z : (Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3))) :
    jetStateOriginalKernel g f w₀ Q ρ profile N σ J i T Ag Af v Ψ (z.2,z.1) =
      jetStateOriginalKernel f g w₀ Q ρ profile N σ J i T Af Ag v Ψ z := by
  unfold jetStateOriginalKernel
  apply integral_congr_ae
  filter_upwards with r
  exact mul_comm _ _
theorem exists_jetState_noncomparable_original_pointwise
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m K L J q : ℕ) (hJ : 1 ≤ J) (hJL : 2*J+(m+2)+1 ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ s, 0 ≤ Ψ s)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ s, Ψ s ≤ W) :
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
        (H*C₁*C₂*M*(2:ℝ)^q + 4*W*S*C₁*(2*(max C₁ C₂*M)+S*C₁))*base^(-loss) := by
  obtain ⟨B,H,S,hB,hH,hS,hkernel⟩ := exists_jetState_noncomparable_full_kernel
    hgnomonic hquadratic m K L J q hJ hJL hΨ hpos hs hW hΨW
  refine ⟨B,H,S,hB,hH,hS,?_⟩
  intro F G Q ρ profile N σ J₀ i T hF hG Dq Dmask E Af Ag hDq hDm hAf hAg hD
    hscale hE f g w₀ v base κ loss hbase hloss hlead hexp hupper z hl hsep hDlarge hfreq hr
  have hzero (s : ℝ) (h : s ≤ 0) : Ψ s = 0 := by
    by_contra hn
    have hp := (hs s hn).1
    linarith
  rw [jetStateOriginalKernel_eq_volume f g w₀ Q ρ profile N σ J₀ i T Af Ag v
    hΨ.continuous.measurable hpos hzero z]
  have hp := hkernel F G Q ρ profile N σ J₀ i T hF hG Dq Dmask E Af Ag
    hDq hDm hAf hAg hD hscale hE f g z.1.1 z.1.2 z.2.1 z.2.2
    (normalizeToSphere w₀ (z.1.1-z.1.2)) (normalizeToSphere w₀ (z.2.1-z.2.2))
    v _ _ base κ hl dist_nonneg hsep hbase hDlarge hupper hr
  exact hp.trans (noncomparable_kernel_scale hbase hfreq hloss hlead hexp hH hW hS
    (sq_nonneg _) (sq_nonneg _) measureReal_nonneg)
theorem lintegral_norm_restrict_le_of_bound {X : Type} [MeasurableSpace X]
    (μ : Measure X) {U : Set X} (hU : MeasurableSet U) (f : X → ℂ) {C : ℝ}
    (hbound : ∀ x ∈ U, ‖f x‖ ≤ C) :
    (∫⁻ x in U, ENNReal.ofReal ‖f x‖ ∂μ) ≤ ENNReal.ofReal C*μ U := by
  calc
    _ ≤ ∫⁻ _x in U, ENNReal.ofReal C ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hU] with x hx
      exact ENNReal.ofReal_le_ofReal (hbound x hx)
    _ = _ := by simp only [lintegral_const,Measure.restrict_apply_univ]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open PlanarFalconer (PolicyDescriptor)
theorem leftNoncomparableFar_measurable (d a h : ℕ) :
    MeasurableSet (leftNoncomparableFar d a h) := by
  apply (farDisplacementRegion_measurable d a h).inter
  exact measurableSet_lt
    (show Measurable (fun z : (Space d × Space d) × (Space d × Space d) =>
      2*dist z.2.1 z.2.2) by fun_prop)
    (by fun_prop)
theorem rightNoncomparableFar_measurable (d a h : ℕ) :
    MeasurableSet (rightNoncomparableFar d a h) := by
  apply (farDisplacementRegion_measurable d a h).inter
  exact measurableSet_lt
    (show Measurable (fun z : (Space d × Space d) × (Space d × Space d) =>
      2*dist z.1.1 z.1.2) by fun_prop)
    (by fun_prop)
theorem farDisplacementRegion_subset_split (d a h : ℕ) :
    farDisplacementRegion d a h ⊆
      (leftNoncomparableFar d a h ∪ rightNoncomparableFar d a h) ∪ comparableFarRegion d a h := by
  intro z hz
  by_cases hl : 2*dist z.2.1 z.2.2 < dist z.1.1 z.1.2
  · exact Or.inl (Or.inl ⟨hz,hl⟩)
  by_cases hr : 2*dist z.1.1 z.1.2 < dist z.2.1 z.2.2
  · exact Or.inl (Or.inr ⟨hz,hr⟩)
  apply Or.inr
  refine ⟨hz.1,hz.2,max_le ?_ (le_of_not_gt hr),max_le (le_of_not_gt hl) ?_⟩
  · have hd : 0 ≤ dist z.1.1 z.1.2 := dist_nonneg
    linarith
  · have hd : 0 ≤ dist z.2.1 z.2.2 := dist_nonneg
    linarith
theorem lintegral_far_split_bands (d a h : ℕ)
    (μ : Measure ((Space d × Space d) × (Space d × Space d)))
    (F : ((Space d × Space d) × (Space d × Space d)) → ℝ≥0∞) :
    (∫⁻ z in farDisplacementRegion d a h, F z ∂μ) ≤
      (∫⁻ z in leftNoncomparableFar d a h, F z ∂μ) +
      (∫⁻ z in rightNoncomparableFar d a h, F z ∂μ) +
      ∑ b ∈ Finset.Icc (a+9) (h+6),
        ∫⁻ z in comparableFarRegion d a h ∩ comparableLengthBand d b, F z ∂μ := by
  calc
    _ ≤ ∫⁻ z in (leftNoncomparableFar d a h ∪ rightNoncomparableFar d a h) ∪
        comparableFarRegion d a h, F z ∂μ :=
      lintegral_mono' (Measure.restrict_mono_set μ (farDisplacementRegion_subset_split d a h))
        (fun _ => le_rfl)
    _ ≤ (∫⁻ z in leftNoncomparableFar d a h ∪ rightNoncomparableFar d a h, F z ∂μ) +
        ∫⁻ z in comparableFarRegion d a h, F z ∂μ := lintegral_union_le _ _ _
    _ ≤ _ := add_le_add (lintegral_union_le _ _ _)
      (lintegral_comparable_bands_le d a h μ F (subset_refl _))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
 theorem shell_regime_of_lower_distance {Ψ : ℝ → ℝ}
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    (v D base κ ℓ d : ℝ) (hℓ : 0 < ℓ) (hd : ℓ ≤ d)
    (hfreq : 1 ≤ ((2:ℝ)^v/4)*ℓ)
    (hscale : D^2/(((2:ℝ)^v/4)*ℓ) ≤ base^(-κ)) :
    ∀ r, Ψ (r/(2:ℝ)^v) ≠ 0 → 1 ≤ r*d ∧ D^2/(r*d) ≤ base^(-κ) := by
  intro r hr
  have h2 : 0 < (2:ℝ)^v := by positivity
  have hr0 : (2:ℝ)^v/4 < r := by
    have hh := (lt_div_iff₀ h2).mp (hs _ hr).1
    linarith
  have hmin : 0 < ((2:ℝ)^v/4)*ℓ := mul_pos (by positivity) hℓ
  have hlower : ((2:ℝ)^v/4)*ℓ ≤ r*d :=
    mul_le_mul hr0.le hd hℓ.le (by linarith)
  exact ⟨hfreq.trans hlower,
    (div_le_div_of_nonneg_left (sq_nonneg D) hmin hlower).trans hscale⟩
 theorem comparableFarRegion_lower {d a h : ℕ}
    {z : (Space d × Space d) × (Space d × Space d)}
    (hz : z ∈ comparableFarRegion d a h) :
    4*((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ)) ≤ dist z.1.1 z.1.2 ∧
      4*((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ)) ≤ dist z.2.1 z.2.2 := by
  constructor <;> linarith [hz.2.1,hz.2.2.1,hz.2.2.2]
 theorem leftNoncomparableFar_lower {d a h : ℕ}
    {z : (Space d × Space d) × (Space d × Space d)}
    (hz : z ∈ leftNoncomparableFar d a h) :
    4*((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ)) ≤ dist z.1.1 z.1.2 := by
  have hsep : 2*dist z.2.1 z.2.2 < dist z.1.1 z.1.2 := hz.2
  have hnonneg : 0 ≤ dist z.2.1 z.2.2 := dist_nonneg
  have he : max (dist z.1.1 z.1.2) (dist z.2.1 z.2.2) = dist z.1.1 z.1.2 :=
    max_eq_left (by linarith)
  have hh := hz.1.2
  rw [he] at hh
  have hp : 0 ≤ ((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ)) := by positivity
  linarith
 theorem rightNoncomparableFar_lower {d a h : ℕ}
    {z : (Space d × Space d) × (Space d × Space d)}
    (hz : z ∈ rightNoncomparableFar d a h) :
    4*((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ)) ≤ dist z.2.1 z.2.2 := by
  have hsep : 2*dist z.1.1 z.1.2 < dist z.2.1 z.2.2 := hz.2
  have hnonneg : 0 ≤ dist z.1.1 z.1.2 := dist_nonneg
  have he : max (dist z.1.1 z.1.2) (dist z.2.1 z.2.2) = dist z.2.1 z.2.2 :=
    max_eq_right (by linarith)
  have hh := hz.1.2
  rw [he] at hh
  have hp : 0 ≤ ((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ)) := by positivity
  linarith
 theorem far_band_frequency_mono {b h t : ℕ} (hb : b ≤ h+6) {D : ℝ}
    (hD : D^2 ≤ (2:ℝ)^((t:ℝ)-(h+6:ℕ))) :
    D^2 ≤ (2:ℝ)^((t:ℝ)-b) := by
  apply hD.trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  have hcast : (b:ℝ) ≤ (h+6:ℕ) := by exact_mod_cast hb
  linarith
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem signedRadialCoefficient_integrable {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    (m j k : ℕ) (B G : Space (m+3) → ℂ) (e f : Sphere (m+3))
    (R d₁ d₂ ξ : ℝ) (ε η : Bool) :
    Integrable (fun s : ℝ => stationaryPhase (ξ*s)*
      signedRadialCoefficient m j k Ψ B G e f R d₁ d₂ ε η s) := by
  have hc : HasCompactSupport
      (PlanarFalconer.radialStationaryProfile Ψ (-((m+2:ℕ):ℝ)-(j:ℝ)-(k:ℝ))) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure
      (PlanarFalconer.radialStationaryProfile_tsupport hs _)
  have hcont : Continuous (signedRadialCoefficient m j k Ψ B G e f R d₁ d₂ ε η) :=
    continuous_const.mul (PlanarFalconer.radialStationaryProfile_contDiff hΨ hs _).continuous
  exact ((by unfold stationaryPhase; fun_prop :
    Continuous (fun s : ℝ => stationaryPhase (ξ*s))).mul hcont).integrable_of_hasCompactSupport
      hc.mul_left.mul_left
theorem full_stationary_radial_integral {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    (m J : ℕ) (B G : Space (m+3) → ℂ) (e f : Sphere (m+3))
    {R d₁ d₂ : ℝ} (hR : 0 < R) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    R⁻¹ • (∫ r : ℝ, (Ψ (r/R):ℂ)*stationarySphereApprox m J (r*d₁) B e*
      stationarySphereApprox m J (r*d₂) G f) =
    ∑ ε : Bool, ∑ j ∈ Finset.range J, ∑ η : Bool, ∑ k ∈ Finset.range J,
      PlanarFalconer.radialPhaseIntegral (signedRadialCoefficient m j k Ψ B G e f R d₁ d₂ ε η)
        (R*(stationarySign ε*d₁+stationarySign η*d₂)) := by
  let H := fun (ε : Bool) (j : ℕ) (η : Bool) (k : ℕ) (s : ℝ) =>
    stationaryPhase ((R*(stationarySign ε*d₁+stationarySign η*d₂))*s)*
      signedRadialCoefficient m j k Ψ B G e f R d₁ d₂ ε η s
  have hi (ε : Bool) (j : ℕ) (η : Bool) (k : ℕ) : Integrable (H ε j η k) :=
    signedRadialCoefficient_integrable hΨ hs m j k B G e f R d₁ d₂ _ ε η
  calc
    _ = ∫ s : ℝ, (Ψ s:ℂ)*stationarySphereApprox m J (R*s*d₁) B e*
        stationarySphereApprox m J (R*s*d₂) G f := by
      have hh := Measure.integral_comp_mul_left
        (fun r : ℝ => (Ψ (r/R):ℂ)*stationarySphereApprox m J (r*d₁) B e*
          stationarySphereApprox m J (r*d₂) G f) R
      simpa only [mul_div_cancel_left₀ _ hR.ne',abs_of_pos hR,
        abs_of_pos (inv_pos.mpr hR)] using hh.symm
    _ = ∫ s : ℝ, ∑ ε : Bool, ∑ j ∈ Finset.range J,
        ∑ η : Bool, ∑ k ∈ Finset.range J, H ε j η k s := by
      apply integral_congr_ae
      filter_upwards with s
      exact stationarySphereApprox_radial_sum m J Ψ hs B G e f hR hd₁ hd₂ s
    _ = _ := by
      rw [integral_finsetSum _ (fun ε _ => integrable_finsetSum _ (fun j _ =>
        integrable_finsetSum _ (fun η _ => integrable_finsetSum _ (fun k _ => hi ε j η k))))]
      apply Finset.sum_congr rfl
      intro ε _
      rw [integral_finsetSum _ (fun j _ =>
        integrable_finsetSum _ (fun η _ => integrable_finsetSum _ (fun k _ => hi ε j η k)))]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_finsetSum _ (fun η _ => integrable_finsetSum _ (fun k _ => hi ε j η k))]
      apply Finset.sum_congr rfl
      intro η _
      rw [integral_finsetSum _ (fun k _ => hi ε j η k)]
      apply Finset.sum_congr rfl
      intro k _
      apply integral_congr_ae
      filter_upwards with s
      dsimp [H,stationaryPhase,PlanarFalconer.radialPhaseIntegral]
      congr 2
      push_cast
      ring
theorem full_stationary_radial_bound {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    (m J : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (B G : Space (m+3) → ℂ),
      ContDiff ℝ ∞ B → ContDiff ℝ ∞ G →
      ∀ C E D R d₁ d₂ : ℝ, 0 ≤ C → 0 ≤ E → 1 ≤ D →
      0 < R → 0 < d₁ → 0 < d₂ → D^2 ≤ R*d₁ → D^2 ≤ R*d₂ →
      (∀ t ≤ 2*J, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ t B w‖ ≤ C*D^t) →
      (∀ t ≤ 2*J, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ t G w‖ ≤ E*D^t) →
      ∀ e f : Sphere (m+3),
      ‖R⁻¹ • (∫ r : ℝ, (Ψ (r/R):ℂ)*stationarySphereApprox m J (r*d₁) B e*
        stationarySphereApprox m J (r*d₂) G f)‖ ≤
      H*C*E*((R*d₁)^(-((m+2:ℕ):ℝ)/2)*(R*d₂)^(-((m+2:ℕ):ℝ)/2))/
        (1+R*|d₁-d₂|)^2 := by
  choose H hH hb using fun j k => signed_radial_kernel m j k hΨ hs
  let Htotal := ∑ _ε : Bool, ∑ j ∈ Finset.range J, ∑ _η : Bool, ∑ k ∈ Finset.range J, H j k
  refine ⟨Htotal,Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hH _ _)))),?_⟩
  intro B G hB hG C E D R d₁ d₂ hC hE hD hR hd₁ hd₂ hD₁ hD₂ hderB hderG e f
  rw [full_stationary_radial_integral hΨ hs m J B G e f hR hd₁ hd₂]
  calc
    _ ≤ ∑ _ε : Bool, ∑ j ∈ Finset.range J, ∑ _η : Bool, ∑ k ∈ Finset.range J,
        H j k*C*E*((R*d₁)^(-((m+2:ℕ):ℝ)/2)*(R*d₂)^(-((m+2:ℕ):ℝ)/2))/
          (1+R*|d₁-d₂|)^2 := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro ε _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j hj
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro η _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k hk
      exact hb j k B G hB hG C E D R d₁ d₂ hC hE hD hR hd₁ hd₂ hD₁ hD₂
        (fun t ht => hderB t (ht.trans (Nat.mul_le_mul_left 2 (Nat.le_of_lt (Finset.mem_range.mp hj)))))
        (fun t ht => hderG t (ht.trans (Nat.mul_le_mul_left 2 (Nat.le_of_lt (Finset.mem_range.mp hk))))) e f ε η
    _ = _ := by simp only [Htotal,Finset.sum_mul,Finset.sum_div]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
theorem exists_jetState_far_radial_kernel (m K L J : ℕ) (hJL : 2*J ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4) :
    ∃ B H : ℝ, 1 ≤ B ∧ 0 ≤ H ∧
      ∀ (F : Finset PolicyDescriptor) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
        (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J₀ i : ℕ)
        (S : PolicyDescriptor → Finset (Sphere (m+3))),
      (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ Dq Dmask E A : ℝ, 0 ≤ Dq → 1 ≤ Dmask → 0 < A →
      1 ≤ 2*(E+Dq) → (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ Dmask) →
      (F.card:ℝ)*B*Dmask ≤ E →
      ∀ (f g : DescriptorJetSymbol (m+1) K L F Dq) (x x' y y' : Space (m+3))
        (e e' : Sphere (m+3)),
      ∀ R d₁ d₂ : ℝ, 0 < R → 0 < d₁ → 0 < d₂ →
      (2*(E+Dq))^2 ≤ R*d₁ → (2*(E+Dq))^2 ≤ R*d₂ →
      ‖R⁻¹ • (∫ r : ℝ, (Ψ (r/R):ℂ)*
        stationarySphereApprox m J (r*d₁) (f.pairAmbient Q ρ profile N σ J₀ i S A x x') e*
        stationarySphereApprox m J (r*d₂) (g.pairAmbient Q ρ profile N σ J₀ i S A y y') e')‖ ≤
      H*(B^K*A⁻¹)^4*((R*d₁)^(-((m+2:ℕ):ℝ)/2)*(R*d₂)^(-((m+2:ℕ):ℝ)/2))/
        (1+R*|d₁-d₂|)^2 := by
  obtain ⟨B,hB,hbudget⟩ := exists_descriptorJetSymbol_pair_budget (m+1) K L
  obtain ⟨C,hC,hkernel⟩ := full_stationary_radial_bound hΨ hs m J
  refine ⟨B,C,hB,hC,?_⟩
  intro F Q ρ profile N σ J₀ i S hsep Dq Dmask E A hDq hDm hA hD hscale hE
    f g x x' y y' e e' R d₁ d₂ hR hd₁ hd₂ hscale₁ hscale₂
  have hf (t : ℕ) (ht : t ≤ 2*J) (w : Sphere (m+3)) :=
    hbudget F Q ρ profile N σ J₀ i S hsep Dq Dmask E A hDq hDm hA hscale hE f x x' t
      (ht.trans hJL) w
  have hg (t : ℕ) (ht : t ≤ 2*J) (w : Sphere (m+3)) :=
    hbudget F Q ρ profile N σ J₀ i S hsep Dq Dmask E A hDq hDm hA hscale hE g y y' t
      (ht.trans hJL) w
  have h := hkernel _ _ (f.pairAmbient_smooth Q ρ profile N σ J₀ i S A x x')
    (g.pairAmbient_smooth Q ρ profile N σ J₀ i S A y y') _ _ _ R d₁ d₂
    (sq_nonneg _) (sq_nonneg _) hD hR hd₁ hd₂ hscale₁ hscale₂ hf hg e e'
  apply h.trans_eq
  ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorJetSymbol
theorem stationarySphereApprox_eq_zero_of_not_tested {m K L : ℕ}
    {F H : Finset PolicyDescriptor} {Dq : ℝ}
    (f : DescriptorJetSymbol (m+1) K L F Dq) (hHF : H ⊆ F)
    (w₀ : Sphere (m+3)) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
    (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (S : PolicyDescriptor → Finset (Sphere (m+3))) (A : ℝ) (x y : Space (m+3))
    (hbad : (x,y) ∉ descriptorPairTests w₀ Q ρ profile N σ J (i+1) H)
    (M : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) :
    stationarySphereApprox m M Λ (f.pairAmbient Q ρ profile N σ J i S A x y)
      (normalizeToSphere w₀ (x-y)) = 0 := by
  have hc (j : ℕ) (ε : Bool) : signedStationaryCoefficient m j Λ
      (f.pairAmbient Q ρ profile N σ J i S A x y) (normalizeToSphere w₀ (x-y)) ε = 0 := by
    by_contra hn
    apply hbad
    intro b hb
    exact f.signed_stationary_support Q ρ profile N σ J i S A x y
      (normalizeToSphere w₀ (x-y)) j Λ ε hn b (hHF hb)
  rw [stationarySphereApprox_pole_sum m M hΛ]
  simp only [stationaryPoleTerm, hc, mul_zero, Finset.sum_const_zero]
end DescriptorJetSymbol
theorem jetStateStationaryKernel_eq_zero_of_not_tested {m K L : ℕ}
    {F H : Finset PolicyDescriptor} {Dq : ℝ}
    (f g : DescriptorJetSymbol (m+1) K L F Dq) (hHF : H ⊆ F)
    (w₀ : Sphere (m+3)) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
    (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (S : PolicyDescriptor → Finset (Sphere (m+3))) (A : ℝ)
    (M : ℕ) {R : ℝ} (hR : 0 < R) (Ψ : ℝ → ℝ)
    (hΨ : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    (z : (Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3)))
    (hd₁ : 0 < dist z.1.1 z.1.2) (hd₂ : 0 < dist z.2.1 z.2.2)
    (hbad : z ∉ (descriptorPairTests w₀ Q ρ profile N σ J (i+1) H) ×ˢ
      (descriptorPairTests w₀ Q ρ profile N σ J (i+1) H)) :
    jetStateStationaryKernel f g w₀ Q ρ profile N σ J i S A M R Ψ z = 0 := by
  have hz (r : ℝ) : (Ψ (r/R):ℂ)*
      stationarySphereApprox m M (r*dist z.1.1 z.1.2)
        (f.pairAmbient Q ρ profile N σ J i S A z.1.1 z.1.2)
        (normalizeToSphere w₀ (z.1.1-z.1.2))*
      stationarySphereApprox m M (r*dist z.2.1 z.2.2)
        (g.pairAmbient Q ρ profile N σ J i S A z.2.1 z.2.2)
        (normalizeToSphere w₀ (z.2.1-z.2.2)) = 0 := by
    by_cases hp : Ψ (r/R) = 0
    · simp only [hp, Complex.ofReal_zero, zero_mul]
    have hr : 0 < r := by
      have hh := (lt_div_iff₀ hR).mp (hΨ _ hp).1
      nlinarith
    by_cases hleft : z.1 ∈ descriptorPairTests w₀ Q ρ profile N σ J (i+1) H
    · have hright : z.2 ∉ descriptorPairTests w₀ Q ρ profile N σ J (i+1) H :=
        fun h => hbad ⟨hleft,h⟩
      rw [g.stationarySphereApprox_eq_zero_of_not_tested hHF w₀ Q ρ profile N σ J i S A
        z.2.1 z.2.2 hright M (mul_pos hr hd₂), mul_zero]
    · rw [f.stationarySphereApprox_eq_zero_of_not_tested hHF w₀ Q ρ profile N σ J i S A
        z.1.1 z.1.2 hleft M (mul_pos hr hd₁), mul_zero, zero_mul]
  unfold jetStateStationaryKernel
  simp only [hz, integral_zero, smul_zero]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
private theorem state_pair_sphere_measurable {m K L : ℕ} {F : Finset PolicyDescriptor} {Dq : ℝ}
    (f : DescriptorJetSymbol (m+1) K L F Dq)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (T : PolicyDescriptor → Finset (Sphere (m+3)))
    (A : ℝ) (x y : Space (m+3)) :
    Measurable (fun w : Sphere (m+3) => f.value Q ρ profile N σ J i T A x w *
      star (f.value Q ρ profile N σ J i T A y w)) := by
  have hm : Measurable (fun w : Sphere (m+3) =>
      f.pairAmbient Q ρ profile N σ J i T A x y (w : Space (m+3))) :=
    (f.pairAmbient_smooth Q ρ profile N σ J i T A x y).continuous.measurable.comp
      continuous_subtype_val.measurable
  simpa only [DescriptorJetSymbol.pairAmbient_sphere] using hm
private theorem state_pair_sphere_bound {m K L : ℕ} {F : Finset PolicyDescriptor} {Dq : ℝ}
    (f : DescriptorJetSymbol (m+1) K L F Dq)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (T : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ T b, ∀ z ∈ T b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) (x y : Space (m+3)) (r : ℝ) (e : Sphere (m+3)) :
    ‖sphereOscillation r e (fun w => f.value Q ρ profile N σ J i T A x w *
      star (f.value Q ρ profile N σ J i T A y w))‖ ≤
      ((descriptorJetBound (m+3) K)^K*A⁻¹)^2*(sphereMeasure (m+3)).real univ := by
  apply sphereOscillation_norm_le_of_bound
  intro w
  rw [norm_mul,norm_star,pow_two]
  exact mul_le_mul (f.value_norm_le Q ρ profile N σ J i T hF hA x w)
    (f.value_norm_le Q ρ profile N σ J i T hF hA y w) (norm_nonneg _)
    (mul_nonneg (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _)
      (inv_nonneg.mpr hA.le))
theorem exists_jetState_original_stationary_replacement
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m K L J : ℕ) (hJ : 1 ≤ J) (hJL : 2*J+(m+2)+1 ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (hpos : ∀ s, 0 ≤ Ψ s)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ s, Ψ s ≤ W) :
    ∃ B C : ℝ, 1 ≤ B ∧ 0 ≤ C ∧
      ∀ (F : Finset PolicyDescriptor) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
        (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J₀ i : ℕ)
        (T : PolicyDescriptor → Finset (Sphere (m+3))),
      (∀ b ∈ F, ∀ w ∈ T b, ∀ z ∈ T b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ Dq Dmask E A : ℝ, 0 ≤ Dq → 1 ≤ Dmask → 0 < A →
      1 ≤ 2*(E+Dq) → (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ Dmask) →
      (F.card:ℝ)*B*Dmask ≤ E →
      ∀ (f g : DescriptorJetSymbol (m+1) K L F Dq) (w₀ : Sphere (m+3))
        (v base κ : ℝ), 1 ≤ base → 2*(E+Dq) ≤ base^2 →
      ∀ z : (Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3)),
      (∀ r, Ψ (r/(2:ℝ)^v) ≠ 0 →
        (1 ≤ r*dist z.1.1 z.1.2 ∧ (2*(E+Dq))^2/(r*dist z.1.1 z.1.2) ≤ base^(-κ)) ∧
        (1 ≤ r*dist z.2.1 z.2.2 ∧ (2*(E+Dq))^2/(r*dist z.2.1 z.2.2) ≤ base^(-κ))) →
      let ε := C*(B^K*A⁻¹)^2*base^(-κ*(J:ℝ)+2*(m+3))
      let M := ((descriptorJetBound (m+3) K)^K*A⁻¹)^2*(sphereMeasure (m+3)).real univ
      ‖jetStateOriginalKernel f g w₀ Q ρ profile N σ J₀ i T A A v Ψ z -
        jetStateStationaryKernel f g w₀ Q ρ profile N σ J₀ i T A J ((2:ℝ)^v) Ψ z‖ ≤
        4*W*(ε*(2*M+ε)) := by
  obtain ⟨B,C,hB,hC,hpower⟩ := exists_jetState_far_sphere_power
    hgnomonic hquadratic m J K L hJ hJL
  refine ⟨B,C,hB,hC,?_⟩
  intro F Q ρ profile N σ J₀ i T hF Dq Dmask E A hDq hDm hA hD hscale hE
    f g w₀ v base κ hbase hupper z hregime
  let e := normalizeToSphere w₀ (z.1.1-z.1.2)
  let e' := normalizeToSphere w₀ (z.2.1-z.2.2)
  let Af : ℝ → ℂ := fun r => sphereOscillation (r*dist z.1.1 z.1.2) e
    (fun w => f.value Q ρ profile N σ J₀ i T A z.1.1 w *
      star (f.value Q ρ profile N σ J₀ i T A z.1.2 w))
  let Ag : ℝ → ℂ := fun r => sphereOscillation (r*dist z.2.1 z.2.2) e'
    (fun w => g.value Q ρ profile N σ J₀ i T A z.2.1 w *
      star (g.value Q ρ profile N σ J₀ i T A z.2.2 w))
  let Pf : ℝ → ℂ := fun r => stationarySphereApprox m J (r*dist z.1.1 z.1.2)
    (f.pairAmbient Q ρ profile N σ J₀ i T A z.1.1 z.1.2) e
  let Pg : ℝ → ℂ := fun r => stationarySphereApprox m J (r*dist z.2.1 z.2.2)
    (g.pairAmbient Q ρ profile N σ J₀ i T A z.2.1 z.2.2) e'
  let ε := C*(B^K*A⁻¹)^2*base^(-κ*(J:ℝ)+2*(m+3))
  let M := ((descriptorJetBound (m+3) K)^K*A⁻¹)^2*(sphereMeasure (m+3)).real univ
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hM : 0 ≤ M := mul_nonneg (sq_nonneg _) measureReal_nonneg
  have hfm := state_pair_sphere_measurable f Q ρ profile N σ J₀ i T A z.1.1 z.1.2
  have hgm := state_pair_sphere_measurable g Q ρ profile N σ J₀ i T A z.2.1 z.2.2
  have hAf : Measurable Af := (sphereOscillation_frequency_measurable e _
    hfm).comp (by fun_prop)
  have hAg : Measurable Ag := (sphereOscillation_frequency_measurable e' _
    hgm).comp (by fun_prop)
  have hPf : Measurable Pf := (stationarySphereApprox_frequency_measurable m J _ e).comp (by fun_prop)
  have hPg : Measurable Pg := (stationarySphereApprox_frequency_measurable m J _ e').comp (by fun_prop)
  have herrorf (r : ℝ) (hr : Ψ (r/(2:ℝ)^v) ≠ 0) :=
    hpower F Q ρ profile N σ J₀ i T hF Dq Dmask E A hDq hDm hA hD hscale hE
      f z.1.1 z.1.2 e base (r*dist z.1.1 z.1.2) κ hbase (hregime r hr).1.1
      hupper (hregime r hr).1.2
  have herrorg (r : ℝ) (hr : Ψ (r/(2:ℝ)^v) ≠ 0) :=
    hpower F Q ρ profile N σ J₀ i T hF Dq Dmask E A hDq hDm hA hD hscale hE
      g z.2.1 z.2.2 e' base (r*dist z.2.1 z.2.2) κ hbase (hregime r hr).2.1
      hupper (hregime r hr).2.2
  have h := PlanarFalconer.angular_radial_product_replacement v hΨ hpos hs hW hΨW
    Af Ag Pf Pg hAf hAg hPf hPg (C := M) (ε := ε) hM hε
    (fun r => state_pair_sphere_bound f Q ρ profile N σ J₀ i T hF hA _ _ _ _)
    (fun r => state_pair_sphere_bound g Q ρ profile N σ J₀ i T hF hA _ _ _ _)
    herrorf herrorg
  have hzero (s : ℝ) (hz : s ≤ 0) : Ψ s = 0 := by
    by_contra hn
    have hp := (hs s hn).1
    linarith
  rw [jetStateOriginalKernel_eq_volume f g w₀ Q ρ profile N σ J₀ i T A A v hΨ hpos hzero z]
  simpa only [Af,Ag,Pf,Pg,e,e',ε,M,jetStateStationaryKernel,Complex.real_smul,mul_assoc] using h
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
theorem exists_jetState_original_stationary_power
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m K L J : ℕ) (hJ : 1 ≤ J) (hJL : 2*J+(m+2)+1 ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (hpos : ∀ s, 0 ≤ Ψ s)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ s, Ψ s ≤ W) :
    ∃ B C : ℝ, 1 ≤ B ∧ 0 ≤ C ∧
      ∀ (F : Finset PolicyDescriptor) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
        (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J₀ i : ℕ)
        (T : PolicyDescriptor → Finset (Sphere (m+3))),
      (∀ b ∈ F, ∀ w ∈ T b, ∀ z ∈ T b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ Dq Dmask E A : ℝ, 0 ≤ Dq → 1 ≤ Dmask → 0 < A →
      1 ≤ 2*(E+Dq) → (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ Dmask) →
      (F.card:ℝ)*B*Dmask ≤ E →
      ∀ (f g : DescriptorJetSymbol (m+1) K L F Dq) (w₀ : Sphere (m+3))
        (v base κ loss : ℝ), 1 ≤ base → 0 ≤ loss →
      -κ*(J:ℝ)+2*(m+3) ≤ -loss → 2*(E+Dq) ≤ base^2 →
      ∀ z : (Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3)),
      (∀ r, Ψ (r/(2:ℝ)^v) ≠ 0 →
        (1 ≤ r*dist z.1.1 z.1.2 ∧ (2*(E+Dq))^2/(r*dist z.1.1 z.1.2) ≤ base^(-κ)) ∧
        (1 ≤ r*dist z.2.1 z.2.2 ∧ (2*(E+Dq))^2/(r*dist z.2.1 z.2.2) ≤ base^(-κ))) →
      ‖jetStateOriginalKernel f g w₀ Q ρ profile N σ J₀ i T A A v Ψ z -
        jetStateStationaryKernel f g w₀ Q ρ profile N σ J₀ i T A J ((2:ℝ)^v) Ψ z‖ ≤
        C*(B^K*A⁻¹)^4*base^(-loss) := by
  obtain ⟨B₀,C₀,hB₀,hC₀,hreplace⟩ := exists_jetState_original_stationary_replacement
    hgnomonic hquadratic m K L J hJ hJL hΨ hpos hs hW hΨW
  let B := max B₀ (descriptorJetBound (m+3) K)
  let C := 4*W*C₀*(2*(sphereMeasure (m+3)).real univ+C₀)
  have hB : 1 ≤ B := hB₀.trans (le_max_left _ _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨B,C,hB,hC,?_⟩
  intro F Q ρ profile N σ J₀ i T hF Dq Dmask E A hDq hDm hA hD hscale hE
    f g w₀ v base κ loss hbase hloss hexp hupper z hregime
  have hE₀ : (F.card:ℝ)*B₀*Dmask ≤ E := by
    apply le_trans _ hE
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left B₀ _) (Nat.cast_nonneg _))
      (zero_le_one.trans hDm)
  have hp := hreplace F Q ρ profile N σ J₀ i T hF Dq Dmask E A
    hDq hDm hA hD hscale hE₀ f g w₀ v base κ hbase hupper z hregime
  have hi : 0 ≤ A⁻¹ := inv_nonneg.mpr hA.le
  have hB₀pos : 0 ≤ B₀ := zero_le_one.trans hB₀
  have hJpos : 0 ≤ descriptorJetBound (m+3) K :=
    zero_le_one.trans (descriptorJetBound_one_le _ _)
  have hpow₀ : (B₀^K*A⁻¹)^2 ≤ (B^K*A⁻¹)^2 :=
    pow_le_pow_left₀ (mul_nonneg (pow_nonneg hB₀pos _) hi)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB₀pos (le_max_left _ _) _) hi) 2
  have hpowJ : ((descriptorJetBound (m+3) K)^K*A⁻¹)^2 ≤ (B^K*A⁻¹)^2 :=
    pow_le_pow_left₀ (mul_nonneg (pow_nonneg hJpos _) hi)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hJpos (le_max_right _ _) _) hi) 2
  have herr := noncomparable_stationary_error_scale
    (S := C₀) (C := (B₀^K*A⁻¹)^2)
    (M := ((descriptorJetBound (m+3) K)^K*A⁻¹)^2*(sphereMeasure (m+3)).real univ)
    hbase hloss hexp hW hC₀ (sq_nonneg _) (by positivity)
  have hpoly : 4*W*C₀*(B₀^K*A⁻¹)^2*
      (2*(((descriptorJetBound (m+3) K)^K*A⁻¹)^2*(sphereMeasure (m+3)).real univ)+
        C₀*(B₀^K*A⁻¹)^2) ≤ C*(B^K*A⁻¹)^4 := by
    calc
      _ ≤ 4*W*C₀*(B^K*A⁻¹)^2*
          (2*((B^K*A⁻¹)^2*(sphereMeasure (m+3)).real univ)+C₀*(B^K*A⁻¹)^2) := by
        gcongr
      _ = _ := by dsimp [C]; ring
  exact hp.trans (herr.trans (mul_le_mul_of_nonneg_right hpoly (by positivity)))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
private theorem card_filtered_pairs_le {α : Type} [DecidableEq α]
    (S : Finset α) (G : α → α → Prop) [DecidableRel G] (D : ℕ)
    (hD : ∀ x ∈ S, (S.filter (G x)).card ≤ D) :
    ((S ×ˢ S).filter (fun z => G z.1 z.2)).card ≤ S.card*D := by
  have hsub : (S ×ˢ S).filter (fun z => G z.1 z.2) ⊆
      S.biUnion (fun x => (S.filter (G x)).image (fun y => (x,y))) := by
    intro z hz
    obtain ⟨hz,hG⟩ := Finset.mem_filter.mp hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
    exact Finset.mem_biUnion.mpr ⟨z.1,hx,Finset.mem_image.mpr
      ⟨z.2,Finset.mem_filter.mpr ⟨hy,hG⟩,rfl⟩⟩
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ S, ((S.filter (G x)).image (fun y => (x,y))).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ S, D := Finset.sum_le_sum (fun x hx =>
      Finset.card_image_le.trans (hD x hx))
    _ = _ := by simp
theorem farCellPartners_card {d : ℕ} (P : DyadicCube d) (hP : 0 < P.side)
    (ρ : Measure (Space d)) (n : ℕ) :
    (farCellPartners P ρ n).card ≤
      (P.occupiedPaths ρ n).card*(2*(1100*(d+1))+1)^d := by
  let S := P.occupiedPaths ρ n
  have hsub : farCellPartners P ρ n ⊆ (S ×ˢ S).filter (fun z =>
      ‖(P.descendant z.2).center-(P.descendant z.1).center‖ ≤
        1100*((d:ℝ)+1)*P.side/(2:ℝ)^n) := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.2⟩
  apply (Finset.card_le_card hsub).trans
  apply card_filtered_pairs_le (P.occupiedPaths ρ n) (fun x y =>
    ‖(P.descendant y).center-(P.descendant x).center‖ ≤
      1100*((d:ℝ)+1)*P.side/(2:ℝ)^n)
  intro x hx
  apply P.neighbor_card hP _
    (fun p hp => (mem_cubePaths d n p).mp (Finset.mem_filter.mp hp).1) x
    ((mem_cubePaths d n x).mp (Finset.mem_filter.mp hx).1)
  have he : (1100*((d:ℝ)+1)*P.side/(2:ℝ)^n)*((2:ℝ)^n/P.side) =
      (1100*(d+1):ℕ) := by
    push_cast
    field_simp
  exact he.le
theorem farCellPartners_pair_card {d : ℕ} (P Q : DyadicCube d)
    (hP : 0 < P.side) (hQ : 0 < Q.side) (μ ν : Measure (Space d)) (n : ℕ) :
    ((farCellPartners P μ n) ×ˢ (farCellPartners Q ν n)).card ≤
      (2*(1100*(d+1))+1)^(2*d)*
        (P.occupiedPaths μ n ×ˢ Q.occupiedPaths ν n).card := by
  rw [Finset.card_product,Finset.card_product]
  apply (Nat.mul_le_mul (farCellPartners_card P hP μ n) (farCellPartners_card Q hQ ν n)).trans_eq
  rw [Nat.mul_comm 2 d, pow_mul, pow_two]
  ring
theorem farCellPartners_of_comparable_points {d : ℕ} (P : DyadicCube d)
    (hP : 0 < P.side) (ρ : Measure (Space d)) (n : ℕ)
    (u : List (Fin d → Bool) × List (Fin d → Bool))
    (hu : u ∈ P.occupiedPaths ρ n ×ˢ P.occupiedPaths ρ n)
    {x y : Space d} (hx : x ∈ (P.descendant u.1).carrier)
    (hy : y ∈ (P.descendant u.2).carrier)
    (hlo : 256*((d:ℝ)+1)*(P.side/(2:ℝ)^n) < dist x y)
    (hhi : dist x y ≤ 1024*((d:ℝ)+1)*(P.side/(2:ℝ)^n)) :
    u ∈ farCellPartners P ρ n := by
  have hu₁ := (mem_cubePaths d n u.1).mp
    (Finset.mem_filter.mp (Finset.mem_product.mp hu).1).1
  have hu₂ := (mem_cubePaths d n u.2).mp
    (Finset.mem_filter.mp (Finset.mem_product.mp hu).2).1
  have hs₁ : (P.descendant u.1).side = P.side/(2:ℝ)^n := by
    rw [P.descendant_side,hu₁]
  have hs₂ : (P.descendant u.2).side = P.side/(2:ℝ)^n := by
    rw [P.descendant_side,hu₂]
  have hb := ((P.descendant u.1).comparable_points_separate_cells (P.descendant u.2)
    (P.descendant_side_pos hP _) (P.descendant_side_pos hP _) hs₁.le hs₂.le hx hy hlo hhi)
  apply Finset.mem_filter.mpr
  refine ⟨hu,?_,?_⟩
  · have hs : 0 < P.side/(2:ℝ)^n := by positivity
    rw [dist_eq_norm,norm_sub_rev] at hb
    have hdim : 0 < ((d:ℝ)+1)*(P.side/(2:ℝ)^n) := by positivity
    calc
      _ = 125*((d:ℝ)+1)*(P.side/(2:ℝ)^n) := by ring
      _ ≤ _ := by nlinarith [hb.1]
  · rw [dist_eq_norm,norm_sub_rev] at hb
    exact hb.2.trans_eq (by ring)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem fourPointChildMeasure_restrict_eq_zero {d : ℕ} (P Q : DyadicCube d)
    (hP : 0 < P.side) (hQ : 0 < Q.side) (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (n : ℕ)
    (u v : List (Fin d → Bool) × List (Fin d → Bool))
    (hu : u ∈ P.occupiedPaths μ n ×ˢ P.occupiedPaths μ n)
    (hv : v ∈ Q.occupiedPaths ν n ×ˢ Q.occupiedPaths ν n)
    (U : Set ((Space d × Space d) × (Space d × Space d))) (hU : MeasurableSet U)
    (hgeo : ∀ z ∈ U,
      (256*((d:ℝ)+1)*(P.side/(2:ℝ)^n) < dist z.1.1 z.1.2 ∧
        dist z.1.1 z.1.2 ≤ 1024*((d:ℝ)+1)*(P.side/(2:ℝ)^n)) ∧
      (256*((d:ℝ)+1)*(Q.side/(2:ℝ)^n) < dist z.2.1 z.2.2 ∧
        dist z.2.1 z.2.2 ≤ 1024*((d:ℝ)+1)*(Q.side/(2:ℝ)^n)))
    (hbad : (u,v) ∉ farCellPartners P μ n ×ˢ farCellPartners Q ν n) :
    (fourPointChildMeasure P Q μ ν u v).restrict U = 0 := by
  simp only [fourPointChildMeasure, Measure.prod_restrict, Measure.restrict_restrict hU]
  have he : U ∩ (((P.descendant u.1).carrier ×ˢ (P.descendant u.2).carrier) ×ˢ
      ((Q.descendant v.1).carrier ×ˢ (Q.descendant v.2).carrier)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hp,hq⟩ := hgeo z hz.1
    exact hbad (Finset.mem_product.mpr
      ⟨farCellPartners_of_comparable_points P hP μ n u hu hz.2.1.1 hz.2.1.2 hp.1 hp.2,
        farCellPartners_of_comparable_points Q hQ ν n v hv hz.2.2.1 hz.2.2.2 hq.1 hq.2⟩)
  rw [he, Measure.restrict_empty]
theorem originalFourPointMeasure_far_partition {d : ℕ} (P Q : DyadicCube d)
    (hP : 0 < P.side) (hQ : 0 < Q.side) (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (n : ℕ)
    (U : Set ((Space d × Space d) × (Space d × Space d))) (hU : MeasurableSet U)
    (hgeo : ∀ z ∈ U,
      (256*((d:ℝ)+1)*(P.side/(2:ℝ)^n) < dist z.1.1 z.1.2 ∧
        dist z.1.1 z.1.2 ≤ 1024*((d:ℝ)+1)*(P.side/(2:ℝ)^n)) ∧
      (256*((d:ℝ)+1)*(Q.side/(2:ℝ)^n) < dist z.2.1 z.2.2 ∧
        dist z.2.1 z.2.2 ≤ 1024*((d:ℝ)+1)*(Q.side/(2:ℝ)^n))) :
    (originalFourPointMeasure P Q μ ν).restrict U =
      ∑ z ∈ farCellPartners P μ n ×ˢ farCellPartners Q ν n,
        (fourPointChildMeasure P Q μ ν z.1 z.2).restrict U := by
  rw [originalFourPointMeasure_partition P Q μ ν n,
    PlanarFalconer.finite_measure_restrict_sum]
  simp only [PlanarFalconer.finite_measure_restrict_sum]
  rw [← Finset.sum_product (P.occupiedPaths μ n ×ˢ P.occupiedPaths μ n)
    (Q.occupiedPaths ν n ×ˢ Q.occupiedPaths ν n)
    (fun z => (fourPointChildMeasure P Q μ ν z.1 z.2).restrict U)]
  symm
  apply Finset.sum_subset
  · intro z hz
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hz
    exact Finset.mem_product.mpr
      ⟨(Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hv).1⟩
  · intro z hz hbad
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hz
    exact fourPointChildMeasure_restrict_eq_zero P Q hP hQ μ ν n z.1 z.2 hu hv U hU hgeo hbad
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem far_sphere_gain (m : ℕ) {v b d₁ d₂ : ℝ}
    (h₁ : (2:ℝ)^(-b) ≤ d₁) (h₂ : (2:ℝ)^(-b) ≤ d₂) :
    ((2:ℝ)^v*d₁)^(-((m+2:ℕ):ℝ)/2)*
      ((2:ℝ)^v*d₂)^(-((m+2:ℕ):ℝ)/2) ≤
    (2:ℝ)^(-((m+2:ℕ):ℝ)*(v-b)) := by
  let p : ℝ := -((m+2:ℕ):ℝ)/2
  have hd₁ : 0 ≤ d₁ := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (-b)).le.trans h₁
  have hd₂ : 0 ≤ d₂ := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (-b)).le.trans h₂
  have hp : p ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)
  have hbase : (2:ℝ)^v*(2:ℝ)^(-b) = (2:ℝ)^(v-b) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
  have hle (d : ℝ) (hd : (2:ℝ)^(-b) ≤ d) :
      ((2:ℝ)^v*d)^p ≤ ((2:ℝ)^(v-b))^p := by
    apply Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by norm_num) _)
      _ hp
    rw [← hbase]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  change ((2:ℝ)^v*d₁)^p*((2:ℝ)^v*d₂)^p ≤ _
  calc
    _ ≤ ((2:ℝ)^(v-b))^p*((2:ℝ)^(v-b))^p :=
      mul_le_mul (hle d₁ h₁) (hle d₂ h₂) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (v-b)),
        ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      dsimp [p]
      ring
theorem profile_far_prefactor {N : ℕ} (hN : 0 < N)
    (d : ℕ) (m : ℝ → ℝ) (a b : ℕ) (v lam : ℝ) :
    (2:ℝ)^((d:ℝ)*(v-a))*(profileModelMass m N b/profileModelMass m N a)^4*
      (2:ℝ)^(-((d:ℝ)-1)*(v-b))*(2:ℝ)^(-(v-b))*
      ((2:ℝ)^N)^(2*(m ((b:ℝ)/N)-m ((a:ℝ)/N))+4*((d:ℝ)+1)*lam) =
    ((2:ℝ)^N)^(-2*((m ((b:ℝ)/N)-((d:ℝ)/2)*(b:ℝ)/N)-
      (m ((a:ℝ)/N)-((d:ℝ)/2)*(a:ℝ)/N))+4*((d:ℝ)+1)*lam) := by
  have hfreq : (2:ℝ)^((d:ℝ)*(v-a))*(2:ℝ)^(-((d:ℝ)-1)*(v-b))*
      (2:ℝ)^(-(v-b)) = (2:ℝ)^((d:ℝ)*((b:ℝ)-a)) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  calc
    _ = (profileModelMass m N b/profileModelMass m N a)^4*
        ((2:ℝ)^((d:ℝ)*(v-a))*(2:ℝ)^(-((d:ℝ)-1)*(v-b))*(2:ℝ)^(-(v-b)))*
        ((2:ℝ)^N)^(2*(m ((b:ℝ)/N)-m ((a:ℝ)/N))+4*((d:ℝ)+1)*lam) := by ring
    _ = _ := by rw [hfreq]; exact profile_near_prefactor hN d m a b lam
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal ContDiff
open PlanarFalconer (PolicyDescriptor)
private theorem lintegral_supported_pair_bound {d : ℕ}
    (μ ν : Measure (Space d × Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (G H : Set (Space d × Space d))
    (hG : MeasurableSet G) (hH : MeasurableSet H)
    (U : Set ((Space d × Space d) × (Space d × Space d))) (hU : MeasurableSet U)
    (F : ((Space d × Space d) × (Space d × Space d)) → ℂ)
    (k : ((Space d × Space d) × (Space d × Space d)) → ℝ≥0∞)
    (hk : Measurable k) (C : ℝ≥0∞)
    (hb : ∀ z ∈ U, ENNReal.ofReal ‖F z‖ ≤ C*k z)
    (hs : ∀ z ∈ U, z ∉ G ×ˢ H → F z = 0) :
    (∫⁻ z in U, ENNReal.ofReal ‖F z‖ ∂μ.prod ν) ≤
      C*(∫⁻ z in U, k z ∂(μ.restrict G).prod (ν.restrict H)) := by
  have hT : MeasurableSet (G ×ˢ H) := hG.prod hH
  have he : (∫⁻ z in U, ENNReal.ofReal ‖F z‖ ∂μ.prod ν) =
      ∫⁻ z in U, (G ×ˢ H).indicator (fun z => ENNReal.ofReal ‖F z‖) z ∂μ.prod ν := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hU] with z hz
    by_cases ht : z ∈ G ×ˢ H
    · simp only [indicator_of_mem ht]
    · simp only [indicator_of_notMem ht, hs z hz ht, norm_zero, ENNReal.ofReal_zero]
  rw [he, lintegral_indicator hT, Measure.prod_restrict,
    Measure.restrict_restrict hT, Measure.restrict_restrict hU, inter_comm (G ×ˢ H) U]
  calc
    _ ≤ ∫⁻ z in U ∩ (G ×ˢ H), C*k z ∂μ.prod ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hU.inter hT)] with z hz
      exact hb z hz.1
    _ = _ := lintegral_const_mul C hk
theorem exists_jetState_far_tested_integral (m K L J : ℕ) (hJL : 2*J ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4) :
    ∃ B C : ℝ, 1 ≤ B ∧ 0 ≤ C ∧
      ∀ (F H : Finset PolicyDescriptor), H ⊆ F →
      ∀ (w₀ : Sphere (m+3)) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
        [IsFiniteMeasure ρ] (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J₀ i : ℕ)
        (S : PolicyDescriptor → Finset (Sphere (m+3))),
      (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ Dq Dmask E A : ℝ, 0 ≤ Dq → 1 ≤ Dmask → 0 < A →
      1 ≤ 2*(E+Dq) → (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ Dmask) →
      (F.card:ℝ)*B*Dmask ≤ E →
      ∀ (f g : DescriptorJetSymbol (m+1) K L F Dq) (v b : ℝ)
        (P₁ P₂ Q₁ Q₂ : DyadicCube (m+3))
        (U : Set ((Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3)))),
      MeasurableSet U →
      (∀ z ∈ U, (2:ℝ)^(-b) ≤ dist z.1.1 z.1.2 ∧ (2:ℝ)^(-b) ≤ dist z.2.1 z.2.2 ∧
        (2*(E+Dq))^2 ≤ (2:ℝ)^v*dist z.1.1 z.1.2 ∧
        (2*(E+Dq))^2 ≤ (2:ℝ)^v*dist z.2.1 z.2.2) →
      (∫⁻ z in U, ENNReal.ofReal ‖jetStateStationaryKernel f g w₀ Q ρ profile N σ J₀ i S A J
        ((2:ℝ)^v) Ψ z‖
        ∂((ρ.restrict P₁.carrier).prod (ρ.restrict P₂.carrier)).prod
          ((ρ.restrict Q₁.carrier).prod (ρ.restrict Q₂.carrier))) ≤
      ENNReal.ofReal (C*(B^K*A⁻¹)^4*(2:ℝ)^(-((m+2:ℕ):ℝ)*(v-b))) *
        (∫⁻ z in U, ENNReal.ofReal
          (1/(1+(2:ℝ)^v*|dist z.1.1 z.1.2-dist z.2.1 z.2.2|)^2)
          ∂(testedCellPair ρ ρ P₁ P₂ (descriptorPairTests w₀ Q ρ profile N σ J₀ (i+1) H)).prod
            (testedCellPair ρ ρ Q₁ Q₂ (descriptorPairTests w₀ Q ρ profile N σ J₀ (i+1) H))) := by
  obtain ⟨B,C,hB,hC,hkernel⟩ := exists_jetState_far_radial_kernel m K L J hJL hΨ hs
  refine ⟨B,C,hB,hC,?_⟩
  intro F H hHF w₀ Q ρ _ profile N σ J₀ i S hsep Dq Dmask E A hDq hDm hA hD hscale hE
    f g v b P₁ P₂ Q₁ Q₂ U hU hgeo
  apply lintegral_supported_pair_bound _ _ _ _
    (descriptorPairTests_measurable w₀ Q ρ profile N σ J₀ (i+1) H)
    (descriptorPairTests_measurable w₀ Q ρ profile N σ J₀ (i+1) H)
    U hU _ _ (by fun_prop)
  · intro z hz
    obtain ⟨h₁,h₂,hD₁,hD₂⟩ := hgeo z hz
    have hd₁ : 0 < dist z.1.1 z.1.2 := (Real.rpow_pos_of_pos (by norm_num) (-b)).trans_le h₁
    have hd₂ : 0 < dist z.2.1 z.2.2 := (Real.rpow_pos_of_pos (by norm_num) (-b)).trans_le h₂
    have hb := hkernel F Q ρ profile N σ J₀ i S hsep Dq Dmask E A hDq hDm hA hD hscale hE
      f g z.1.1 z.1.2 z.2.1 z.2.2 (normalizeToSphere w₀ (z.1.1-z.1.2))
        (normalizeToSphere w₀ (z.2.1-z.2.2)) ((2:ℝ)^v) _ _ (by positivity) hd₁ hd₂ hD₁ hD₂
    have hgain := far_sphere_gain m (v := v) h₁ h₂
    have hCb : 0 ≤ C*(B^K*A⁻¹)^4 := mul_nonneg hC (by positivity)
    have hb' := hb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgain hCb) (by positivity))
    change ENNReal.ofReal ‖jetStateStationaryKernel f g w₀ Q ρ profile N σ J₀ i S A J
      ((2:ℝ)^v) Ψ z‖ ≤ _
    rw [← ENNReal.ofReal_mul (mul_nonneg hCb (by positivity))]
    apply ENNReal.ofReal_le_ofReal
    simpa only [jetStateStationaryKernel, div_eq_mul_inv, one_div, one_mul, mul_assoc] using hb'
  · intro z hz hbad
    obtain ⟨h₁,h₂,_,_⟩ := hgeo z hz
    exact jetStateStationaryKernel_eq_zero_of_not_tested f g hHF w₀ Q ρ profile N σ J₀ i S A J
      (by positivity) Ψ hs z ((Real.rpow_pos_of_pos (by norm_num) (-b)).trans_le h₁)
      ((Real.rpow_pos_of_pos (by norm_num) (-b)).trans_le h₂) hbad
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
 theorem real_bin_kernel_le_max_collision (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {w : ℝ} (hw : 0 < w) :
    (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (1/(1+|z.1-z.2|/w)^2) ∂μ.prod ν) ≤
      PlanarFalconer.binKernelConstant *
        max ((μ.prod μ) {z : ℝ × ℝ | |z.1-z.2| ≤ w})
          ((ν.prod ν) {z : ℝ × ℝ | |z.1-z.2| ≤ w}) := by
  have hb (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      PlanarFalconer.binL2Norm ρ w ≤
        ((ρ.prod ρ) {z : ℝ × ℝ | |z.1-z.2| ≤ w})^(1/2:ℝ) := by
    have h := PlanarFalconer.real_bin_collision_bound ρ hw
    rw [← PlanarFalconer.binL2Norm_mul_self] at h
    have hh := ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 1/2)
    rw [← pow_two,← ENNReal.rpow_two,← ENNReal.rpow_mul] at hh
    norm_num at hh
    exact hh
  apply (PlanarFalconer.real_bin_decaying_kernel_bound μ ν hw).trans
  apply mul_le_mul' le_rfl
  have hprod := mul_le_mul' (hb μ) (hb ν)
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)] at hprod
  apply hprod.trans
  have hh := ENNReal.rpow_le_rpow (mul_le_mul'
    (le_max_left ((μ.prod μ) {z : ℝ × ℝ | |z.1-z.2| ≤ w})
      ((ν.prod ν) {z : ℝ × ℝ | |z.1-z.2| ≤ w}))
    (le_max_right ((μ.prod μ) {z : ℝ × ℝ | |z.1-z.2| ≤ w})
      ((ν.prod ν) {z : ℝ × ℝ | |z.1-z.2| ≤ w})))
    (by norm_num : (0:ℝ) ≤ 1/2)
  rw [← pow_two,← ENNReal.rpow_two,← ENNReal.rpow_mul] at hh
  norm_num at hh
  exact le_max_iff.mpr hh
 theorem positiveCollision_kernel_max {d : ℕ}
    (w₀ : Sphere d) (Q : DyadicCube d) (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (m : ℝ → ℝ) (A : ℕ → ℝ) (N : ℕ) (σ : ℝ) (J i q a t : ℕ)
    (X Y X' Y' : List (Fin d → Bool)) :
    ENNReal.ofReal ((2:ℝ)^(t-a)*((2:ℝ)^N)^(4*m a)) *
      (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (1/(1+(2:ℝ)^t*|z.1-z.2|)^2)
        ∂(testedCellDistance ρ ρ (Q.descendant X) (Q.descendant Y)
          (policyTestPairs w₀ Q ρ m A N σ J i q a t)).prod
        (testedCellDistance ρ ρ (Q.descendant X') (Q.descendant Y')
          (policyTestPairs w₀ Q ρ m A N σ J i q a t))) ≤
      PlanarFalconer.binKernelConstant *
        max (positiveCollisionCount w₀ Q ρ m A N σ J i q a t X Y)
          (positiveCollisionCount w₀ Q ρ m A N σ J i q a t X' Y') := by
  let μ := testedCellDistance ρ ρ (Q.descendant X) (Q.descendant Y)
    (policyTestPairs w₀ Q ρ m A N σ J i q a t)
  let ν := testedCellDistance ρ ρ (Q.descendant X') (Q.descendant Y')
    (policyTestPairs w₀ Q ρ m A N σ J i q a t)
  let C : ℝ≥0∞ := ENNReal.ofReal ((2:ℝ)^(t-a)*((2:ℝ)^N)^(4*m a))
  have hw : 0 < 1/(2:ℝ)^t := by positivity
  have hh := real_bin_kernel_le_max_collision μ ν hw
  have he (z : ℝ × ℝ) : |z.1-z.2|/(1/(2:ℝ)^t) = (2:ℝ)^t*|z.1-z.2| := by
    simp only [one_div,div_inv_eq_mul,mul_comm]
  simp_rw [he] at hh
  have hwC : 1/(2:ℝ)^t ≤ (100*((d:ℝ)+1))/(2:ℝ)^t := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hμ : (μ.prod μ) {z : ℝ × ℝ | |z.1-z.2| ≤ 1/(2:ℝ)^t} ≤
      (μ.prod μ) {z : ℝ × ℝ | |z.1-z.2| ≤ (100*((d:ℝ)+1))/(2:ℝ)^t} :=
    measure_mono (fun _ hz => hz.trans hwC)
  have hν : (ν.prod ν) {z : ℝ × ℝ | |z.1-z.2| ≤ 1/(2:ℝ)^t} ≤
      (ν.prod ν) {z : ℝ × ℝ | |z.1-z.2| ≤ (100*((d:ℝ)+1))/(2:ℝ)^t} :=
    measure_mono (fun _ hz => hz.trans hwC)
  have h := mul_le_mul' (show C ≤ C from le_rfl)
    (hh.trans (mul_le_mul' le_rfl (max_le_max hμ hν)))
  change C * _ ≤ _
  apply h.trans_eq
  simp only [positiveCollisionCount,← mul_max,μ,ν,C]
  ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem testedCellDistance_lintegral {d : ℕ}
    (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (P Q P' Q' : DyadicCube d) (G H : Set (Space d × Space d))
    (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂(testedCellDistance ρ ρ P Q G).prod (testedCellDistance ρ ρ P' Q' H)) =
    ∫⁻ z, F (dist z.1.1 z.1.2,dist z.2.1 z.2.2)
      ∂(testedCellPair ρ ρ P Q G).prod (testedCellPair ρ ρ P' Q' H) := by
  rw [testedCellDistance,testedCellDistance,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),lintegral_map hF (by fun_prop)]
  rfl
theorem positiveCollision_spatial_kernel_max {d : ℕ}
    (w₀ : Sphere d) (Q : DyadicCube d) (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (m : ℝ → ℝ) (A : ℕ → ℝ) (N : ℕ) (σ : ℝ) (J i q a t : ℕ)
    (X Y X' Y' : List (Fin d → Bool))
    (S : Set ((Space d × Space d) × (Space d × Space d))) :
    ENNReal.ofReal ((2:ℝ)^(t-a)*((2:ℝ)^N)^(4*m a)) *
      (∫⁻ z in S, ENNReal.ofReal (1/(1+(2:ℝ)^t*|dist z.1.1 z.1.2-dist z.2.1 z.2.2|)^2)
        ∂(testedCellPair ρ ρ (Q.descendant X) (Q.descendant Y)
          (policyTestPairs w₀ Q ρ m A N σ J i q a t)).prod
        (testedCellPair ρ ρ (Q.descendant X') (Q.descendant Y')
          (policyTestPairs w₀ Q ρ m A N σ J i q a t))) ≤
      PlanarFalconer.binKernelConstant *
        max (positiveCollisionCount w₀ Q ρ m A N σ J i q a t X Y)
          (positiveCollisionCount w₀ Q ρ m A N σ J i q a t X' Y') := by
  have h := positiveCollision_kernel_max w₀ Q ρ m A N σ J i q a t X Y X' Y'
  rw [testedCellDistance_lintegral ρ _ _ _ _ _ _ _ (by fun_prop)] at h
  apply le_trans _ h
  exact mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem far_positive_kernel_sum_le {d : ℕ}
    (w₀ : Sphere d) (Q : DyadicCube d) (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (m : ℝ → ℝ) (A : ℕ → ℝ) (N : ℕ) (σ : ℝ) (J i q b t : ℕ)
    (X Y : List (Fin d → Bool)) (n : ℕ)
    (S : (List (Fin d → Bool) × List (Fin d → Bool)) →
      (List (Fin d → Bool) × List (Fin d → Bool)) →
        Set ((Space d × Space d) × (Space d × Space d))) :
    (∑ z ∈ (farCellPartners (Q.descendant X) ρ n) ×ˢ
        (farCellPartners (Q.descendant Y) ρ n),
      ENNReal.ofReal ((2:ℝ)^(t-b)*((2:ℝ)^N)^(4*m b)) *
        (∫⁻ v in S z.1 z.2,
          ENNReal.ofReal (1/(1+(2:ℝ)^t*|dist v.1.1 v.1.2-dist v.2.1 v.2.2|)^2)
          ∂(testedCellPair ρ ρ (Q.descendant (X++z.1.1)) (Q.descendant (X++z.1.2))
            (policyTestPairs w₀ Q ρ m A N σ J i q b t)).prod
            (testedCellPair ρ ρ (Q.descendant (Y++z.2.1)) (Q.descendant (Y++z.2.2))
              (policyTestPairs w₀ Q ρ m A N σ J i q b t)))) ≤
      (((farCellPartners (Q.descendant X) ρ n) ×ˢ
        (farCellPartners (Q.descendant Y) ρ n)).card : ℝ≥0∞) *
        PlanarFalconer.binKernelConstant *
        farCollisionMaximum w₀ Q ρ m A N σ J i q b t X Y n := by
  let T := (farCellPartners (Q.descendant X) ρ n) ×ˢ
    (farCellPartners (Q.descendant Y) ρ n)
  calc
    _ ≤ ∑ _z ∈ T, PlanarFalconer.binKernelConstant *
        farCollisionMaximum w₀ Q ρ m A N σ J i q b t X Y n := by
      apply Finset.sum_le_sum
      intro z hz
      exact (positiveCollision_spatial_kernel_max w₀ Q ρ m A N σ J i q b t
        (X++z.1.1) (X++z.1.2) (Y++z.2.1) (Y++z.2.2) (S z.1 z.2)).trans
        (mul_le_mul' le_rfl (Finset.le_sup (s := T) (f := fun z =>
          max (positiveCollisionCount w₀ Q ρ m A N σ J i q b t (X++z.1.1) (X++z.1.2))
            (positiveCollisionCount w₀ Q ρ m A N σ J i q b t (Y++z.2.1) (Y++z.2.2))) hz))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc, T]
theorem farCellPartners_regular_card {d : ℕ} {Q : DyadicCube d}
    {ρ : Measure (Space d)} {N : ℕ} {s lam : ℝ} {m : ℝ → ℝ}
    (h : Regularization.RegularizedProfileData Q ρ N s lam m) (hQ : 0 < Q.side)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N)
    (X Y : List (Fin d → Bool)) (hX : X.length = a) (hY : Y.length = a) :
    (((farCellPartners (Q.descendant X) ρ (b-a)) ×ˢ
      (farCellPartners (Q.descendant Y) ρ (b-a))).card : ℝ) ≤
      ((2*(1100*(d+1))+1)^(2*d):ℕ) *
        ((2:ℝ)^N)^(2*(m ((b:ℝ)/N)-m ((a:ℝ)/N))+4*((d:ℝ)+1)*lam) := by
  have hc := farCellPartners_pair_card (Q.descendant X) (Q.descendant Y)
    (Q.descendant_side_pos hQ X) (Q.descendant_side_pos hQ Y) ρ ρ (b-a)
  have hc' : (((farCellPartners (Q.descendant X) ρ (b-a)) ×ˢ
      (farCellPartners (Q.descendant Y) ρ (b-a))).card : ℝ) ≤
      (((2*(1100*(d+1))+1)^(2*d):ℕ):ℝ) *
        (((Q.descendant X).occupiedPaths ρ (b-a) ×ˢ
          (Q.descendant Y).occupiedPaths ρ (b-a)).card : ℝ) := by exact_mod_cast hc
  exact hc'.trans (mul_le_mul_of_nonneg_left (h.pair_count hab hb X Y hX hY)
    (Nat.cast_nonneg _))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal ContDiff
open PlanarFalconer (PolicyDescriptor)
private theorem originalFourPoint_far_tested_bound {d : ℕ}
    (w₀ : Sphere d) (Q : DyadicCube d) (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (hQ : 0 < Q.side) (profile : ℝ → ℝ) (A : ℕ → ℝ)
    (N : ℕ) (σ : ℝ) (J i q b t : ℕ)
    (X Y : List (Fin d → Bool)) (n : ℕ)
    (U : Set ((Space d × Space d) × (Space d × Space d))) (hU : MeasurableSet U)
    (hgeo : ∀ z ∈ U,
      (256*((d:ℝ)+1)*((Q.descendant X).side/(2:ℝ)^n) < dist z.1.1 z.1.2 ∧
        dist z.1.1 z.1.2 ≤ 1024*((d:ℝ)+1)*((Q.descendant X).side/(2:ℝ)^n)) ∧
      (256*((d:ℝ)+1)*((Q.descendant Y).side/(2:ℝ)^n) < dist z.2.1 z.2.2 ∧
        dist z.2.1 z.2.2 ≤ 1024*((d:ℝ)+1)*((Q.descendant Y).side/(2:ℝ)^n)))
    (K : ((Space d × Space d) × (Space d × Space d)) → ℂ) (C : ℝ≥0∞)
    (hcell : ∀ u ∈ farCellPartners (Q.descendant X) ρ n,
      ∀ v ∈ farCellPartners (Q.descendant Y) ρ n,
      (∫⁻ z in U, ENNReal.ofReal ‖K z‖ ∂fourPointChildMeasure
        (Q.descendant X) (Q.descendant Y) ρ ρ u v) ≤
      C*(∫⁻ z in U,
        ENNReal.ofReal (1/(1+(2:ℝ)^t*|dist z.1.1 z.1.2-dist z.2.1 z.2.2|)^2)
        ∂(testedCellPair ρ ρ (Q.descendant (X++u.1)) (Q.descendant (X++u.2))
          (policyTestPairs w₀ Q ρ profile A N σ J i q b t)).prod
          (testedCellPair ρ ρ (Q.descendant (Y++v.1)) (Q.descendant (Y++v.2))
            (policyTestPairs w₀ Q ρ profile A N σ J i q b t)))) :
    ENNReal.ofReal ((2:ℝ)^(t-b)*((2:ℝ)^N)^(4*profile b)) *
      (∫⁻ z in U, ENNReal.ofReal ‖K z‖
        ∂originalFourPointMeasure (Q.descendant X) (Q.descendant Y) ρ ρ) ≤
      C*(((farCellPartners (Q.descendant X) ρ n) ×ˢ
        (farCellPartners (Q.descendant Y) ρ n)).card : ℝ≥0∞)*
        PlanarFalconer.binKernelConstant *
        farCollisionMaximum w₀ Q ρ profile A N σ J i q b t X Y n := by
  rw [originalFourPointMeasure_far_partition (Q.descendant X) (Q.descendant Y)
    (Q.descendant_side_pos hQ X) (Q.descendant_side_pos hQ Y) ρ ρ n U hU hgeo,
    lintegral_finsetSum_measure, Finset.mul_sum]
  calc
    _ ≤ ∑ z ∈ farCellPartners (Q.descendant X) ρ n ×ˢ
        farCellPartners (Q.descendant Y) ρ n,
      C*(ENNReal.ofReal ((2:ℝ)^(t-b)*((2:ℝ)^N)^(4*profile b)) *
        (∫⁻ x in U,
          ENNReal.ofReal (1/(1+(2:ℝ)^t*|dist x.1.1 x.1.2-dist x.2.1 x.2.2|)^2)
          ∂(testedCellPair ρ ρ (Q.descendant (X++z.1.1)) (Q.descendant (X++z.1.2))
            (policyTestPairs w₀ Q ρ profile A N σ J i q b t)).prod
            (testedCellPair ρ ρ (Q.descendant (Y++z.2.1)) (Q.descendant (Y++z.2.2))
              (policyTestPairs w₀ Q ρ profile A N σ J i q b t)))) := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨hu,hv⟩ := Finset.mem_product.mp hz
      simpa only [mul_left_comm] using mul_le_mul' le_rfl (hcell z.1 hu z.2 hv)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      simpa only [mul_assoc] using mul_le_mul' (le_refl C)
        (far_positive_kernel_sum_le w₀ Q ρ profile A N σ J i q b t X Y n (fun _ _ => U))
theorem exists_jetState_far_collision_integral (m K L M : ℕ) (hML : 2*M ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4) :
    ∃ B C : ℝ, 1 ≤ B ∧ 0 ≤ C ∧
      ∀ (F : Finset PolicyDescriptor) (w₀ : Sphere (m+3))
        (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) [IsFiniteMeasure ρ],
      0 < Q.side → ∀ (profile : ℝ → ℝ) (A : ℕ → ℝ) (N : ℕ) (σ : ℝ)
        (J i q b t : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3))),
      PlanarFalconer.policyDescriptorList A N q b t ⊆ F →
      (∀ c ∈ F, ∀ w ∈ S c, ∀ z ∈ S c, w ≠ z → descriptorMaskRadius N σ c/2 ≤ dist w z) →
      ∀ Dq Dmask E Z : ℝ, 0 ≤ Dq → 1 ≤ Dmask → 0 < Z →
      1 ≤ 2*(E+Dq) → (∀ c ∈ F, (descriptorMaskRadius N σ c)⁻¹ ≤ Dmask) →
      (F.card:ℝ)*B*Dmask ≤ E →
      ∀ (f g : DescriptorJetSymbol (m+1) K L F Dq)
        (X Y : List (Fin (m+3) → Bool)) (n : ℕ)
        (U : Set ((Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3)))),
      MeasurableSet U →
      (∀ z ∈ U,
        (256*(((m+3:ℕ):ℝ)+1)*((Q.descendant X).side/(2:ℝ)^n) < dist z.1.1 z.1.2 ∧
          dist z.1.1 z.1.2 ≤ 1024*(((m+3:ℕ):ℝ)+1)*((Q.descendant X).side/(2:ℝ)^n)) ∧
        (256*(((m+3:ℕ):ℝ)+1)*((Q.descendant Y).side/(2:ℝ)^n) < dist z.2.1 z.2.2 ∧
          dist z.2.1 z.2.2 ≤ 1024*(((m+3:ℕ):ℝ)+1)*((Q.descendant Y).side/(2:ℝ)^n))) →
      (∀ z ∈ U, (2:ℝ)^(-(b:ℝ)) ≤ dist z.1.1 z.1.2 ∧
        (2:ℝ)^(-(b:ℝ)) ≤ dist z.2.1 z.2.2 ∧
        (2*(E+Dq))^2 ≤ (2:ℝ)^t*dist z.1.1 z.1.2 ∧
        (2*(E+Dq))^2 ≤ (2:ℝ)^t*dist z.2.1 z.2.2) →
      ENNReal.ofReal ((2:ℝ)^(t-b)*((2:ℝ)^N)^(4*profile b)) *
        (∫⁻ z in U, ENNReal.ofReal ‖jetStateStationaryKernel f g w₀ Q ρ profile N σ J i S Z M
          ((2:ℝ)^t) Ψ z‖
          ∂originalFourPointMeasure (Q.descendant X) (Q.descendant Y) ρ ρ) ≤
      ENNReal.ofReal (C*(B^K*Z⁻¹)^4*(2:ℝ)^(-((m+2:ℕ):ℝ)*((t:ℝ)-b))) *
        (((farCellPartners (Q.descendant X) ρ n) ×ˢ
          (farCellPartners (Q.descendant Y) ρ n)).card : ℝ≥0∞) *
        PlanarFalconer.binKernelConstant *
        farCollisionMaximum w₀ Q ρ profile A N σ J (i+1) q b t X Y n := by
  obtain ⟨B,C,hB,hC,hbound⟩ := exists_jetState_far_tested_integral m K L M hML hΨ hs
  refine ⟨B,C,hB,hC,?_⟩
  intro F w₀ Q ρ _ hQ profile A N σ J i q b t S hHF hsep Dq Dmask E Z
    hDq hDm hZ hD hscale hE f g X Y n U hU hgeo hfreq
  apply originalFourPoint_far_tested_bound w₀ Q ρ hQ profile A N σ J (i+1) q b t
    X Y n U hU hgeo
  intro u _ v _
  simpa only [fourPointChildMeasure,Q.descendant_append,policyTestPairs,Real.rpow_natCast] using
    hbound F (PlanarFalconer.policyDescriptorList A N q b t) hHF w₀ Q ρ profile N σ J i S
      hsep Dq Dmask E Z hDq hDm hZ hD hscale hE f g t b
      ((Q.descendant X).descendant u.1) ((Q.descendant X).descendant u.2)
      ((Q.descendant Y).descendant v.1) ((Q.descendant Y).descendant v.2) U hU
      (by simpa only [Real.rpow_natCast] using hfreq)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem profile_far_collision_normalization {N : ℕ} (hN : 0 < N)
    (d : ℕ) (m : ℝ → ℝ) (a b : ℕ) (v lam : ℝ) :
    ((2:ℝ)^((d:ℝ)*(v-a))*(profileModelMass m N a)⁻¹^4*
        (2:ℝ)^(-((d:ℝ)-1)*(v-b)) /
      ((2:ℝ)^(v-b)*(profileModelMass m N b)⁻¹^4)) *
        ((2:ℝ)^N)^(2*(m ((b:ℝ)/N)-m ((a:ℝ)/N))+4*((d:ℝ)+1)*lam) =
      ((2:ℝ)^N)^(-2*((m ((b:ℝ)/N)-((d:ℝ)/2)*(b:ℝ)/N)-
        (m ((a:ℝ)/N)-((d:ℝ)/2)*(a:ℝ)/N))+4*((d:ℝ)+1)*lam) := by
  have ha : profileModelMass m N a ≠ 0 := by unfold profileModelMass; positivity
  have hb : profileModelMass m N b ≠ 0 := by unfold profileModelMass; positivity
  have hv : (2:ℝ)^(v-b) ≠ 0 := by positivity
  have hi : ((2:ℝ)^((d:ℝ)*(v-a))*(profileModelMass m N a)⁻¹^4*
        (2:ℝ)^(-((d:ℝ)-1)*(v-b)) /
      ((2:ℝ)^(v-b)*(profileModelMass m N b)⁻¹^4)) =
      (2:ℝ)^((d:ℝ)*(v-a))*(profileModelMass m N b/profileModelMass m N a)^4*
        (2:ℝ)^(-((d:ℝ)-1)*(v-b))*(2:ℝ)^(-(v-b)) := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
  rw [hi]
  exact profile_far_prefactor hN d m a b v lam
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped ENNReal
private theorem real_scaled_bound {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (_hγ : 0 ≤ γ) {I X : ℝ≥0∞}
    (h : ENNReal.ofReal β * I ≤ ENNReal.ofReal γ * X) :
    ENNReal.ofReal α * I ≤ ENNReal.ofReal (α*γ/β) * X := by
  have hab : 0 ≤ α/β := div_nonneg hα hβ.le
  calc
    _ = ENNReal.ofReal (α/β) * (ENNReal.ofReal β * I) := by
      rw [← mul_assoc,← ENNReal.ofReal_mul hab,div_mul_cancel₀ α hβ.ne']
    _ ≤ ENNReal.ofReal (α/β) * (ENNReal.ofReal γ * X) := mul_le_mul' le_rfl h
    _ = _ := by
      rw [← mul_assoc,← ENNReal.ofReal_mul hab]
      congr 2
      ring
 theorem profile_far_collision_bound {N : ℕ} (hN : 0 < N)
    (d : ℕ) (profile : ℝ → ℝ) (a b : ℕ) (v lam : ℝ)
    {C Cdim : ℝ} (hC : 0 ≤ C) (hCdim : 0 ≤ Cdim)
    {card : ℕ}
    (hcard : (card:ℝ) ≤ Cdim*((2:ℝ)^N)^(
      2*(profile ((b:ℝ)/N)-profile ((a:ℝ)/N))+4*((d:ℝ)+1)*lam))
    {I X : ℝ≥0∞}
    (h : ENNReal.ofReal ((2:ℝ)^(v-b)*(profileModelMass profile N b)⁻¹^4)*I ≤
      ENNReal.ofReal (C*(2:ℝ)^(-((d:ℝ)-1)*(v-b)))*(card:ℝ≥0∞)*X) :
    ENNReal.ofReal ((2:ℝ)^((d:ℝ)*(v-a))*(profileModelMass profile N a)⁻¹^4)*I ≤
      ENNReal.ofReal (C*Cdim*((2:ℝ)^N)^(
        -2*((profile ((b:ℝ)/N)-((d:ℝ)/2)*(b:ℝ)/N)-
          (profile ((a:ℝ)/N)-((d:ℝ)/2)*(a:ℝ)/N))+4*((d:ℝ)+1)*lam))*X := by
  let α := (2:ℝ)^((d:ℝ)*(v-a))*(profileModelMass profile N a)⁻¹^4
  let β := (2:ℝ)^(v-b)*(profileModelMass profile N b)⁻¹^4
  let G := (2:ℝ)^(-((d:ℝ)-1)*(v-b))
  let R := ((2:ℝ)^N)^(2*(profile ((b:ℝ)/N)-profile ((a:ℝ)/N))+4*((d:ℝ)+1)*lam)
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hβ : 0 < β := by dsimp [β,profileModelMass]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hc : (card:ℝ≥0∞) ≤ ENNReal.ofReal (Cdim*R) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcard
  have h' : ENNReal.ofReal β*I ≤ ENNReal.ofReal (C*G*Cdim*R)*X := by
    calc
      _ ≤ ENNReal.ofReal (C*G)*(card:ℝ≥0∞)*X := h
      _ ≤ ENNReal.ofReal (C*G)*ENNReal.ofReal (Cdim*R)*X :=
        mul_le_mul' (mul_le_mul' le_rfl hc) le_rfl
      _ = _ := by rw [← ENNReal.ofReal_mul (mul_nonneg hC hG)]; congr 2; ring
  have hscale := real_scaled_bound hα hβ
    (mul_nonneg (mul_nonneg (mul_nonneg hC hG) hCdim) hR) h'
  have he : α*(C*G*Cdim*R)/β = C*Cdim*((2:ℝ)^N)^(
        -2*((profile ((b:ℝ)/N)-((d:ℝ)/2)*(b:ℝ)/N)-
          (profile ((a:ℝ)/N)-((d:ℝ)/2)*(a:ℝ)/N))+4*((d:ℝ)+1)*lam) := by
    calc
      _ = C*Cdim*((α*G/β)*R) := by ring
      _ = _ := by rw [profile_far_collision_normalization hN d profile a b v lam]
  simpa only [he,α] using hscale
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem lintegral_norm_replacement {X : Type} [MeasurableSpace X]
    (μ : Measure X) {U : Set X} (hU : MeasurableSet U)
    (f g : X → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (herror : ∀ x ∈ U, ‖f x-g x‖ ≤ ε) :
    (∫⁻ x in U, ENNReal.ofReal ‖f x‖ ∂μ) ≤
      (∫⁻ x in U, ENNReal.ofReal ‖g x‖ ∂μ) + ENNReal.ofReal ε * μ U := by
  calc
    _ ≤ ∫⁻ x in U, ENNReal.ofReal ‖g x‖ + ENNReal.ofReal ε ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hU] with x hx
      rw [← ENNReal.ofReal_add (norm_nonneg _) hε]
      apply ENNReal.ofReal_le_ofReal
      calc
        ‖f x‖ = ‖g x+(f x-g x)‖ := by congr 1; ring
        _ ≤ ‖g x‖+‖f x-g x‖ := norm_add_le _ _
        _ ≤ _ := add_le_add le_rfl (herror x hx)
    _ = _ := by rw [lintegral_add_right _ measurable_const,lintegral_const,Measure.restrict_apply_univ]
theorem profileModelMass_inv_four (profile : ℝ → ℝ) (N b : ℕ) :
    (profileModelMass profile N b)⁻¹^4 = ((2:ℝ)^N)^(4*profile ((b:ℝ)/N)) := by
  have hR : 0 < (2:ℝ)^N := by positivity
  rw [profileModelMass,Real.rpow_neg hR.le,inv_inv,← Real.rpow_natCast,← Real.rpow_mul hR.le]
  congr 1
  ring
theorem profile_collision_scale (profile : ℝ → ℝ) (N : ℕ)
    {b t : ℕ} (hbt : b ≤ t) :
    (2:ℝ)^(t-b)*((2:ℝ)^N)^(4*profile ((b:ℝ)/N)) =
      (2:ℝ)^((t:ℝ)-b)*(profileModelMass profile N b)⁻¹^4 := by
  rw [profileModelMass_inv_four,← Nat.cast_sub hbt,Real.rpow_natCast]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal ContDiff
open PlanarFalconer (PolicyDescriptor)
theorem exists_jetState_far_band (m K L M : ℕ) (hML : 2*M ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4) :
    ∃ B C : ℝ, 1 ≤ B ∧ 0 ≤ C ∧
      ∀ (F : Finset PolicyDescriptor) (w₀ : Sphere (m+3))
        (Q : DyadicCube (m+3)), Q.side = 1 →
      ∀ (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ) (N : ℕ) (s lam : ℝ),
      Regularization.RegularizedProfileData Q ρ N s lam profile → 0 < N →
      ∀ (A : ℕ → ℝ) (σ : ℝ) (J i q a b t : ℕ), a ≤ b → b ≤ N → b ≤ t →
      ∀ (S : PolicyDescriptor → Finset (Sphere (m+3))),
      PlanarFalconer.policyDescriptorList A N q b t ⊆ F →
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
        (PlanarFalconer.binKernelConstant *
          farCollisionMaximum w₀ Q ρ (fun s => profile (s/N)) A N σ J (i+1) q b t X Y (b-a)) := by
  obtain ⟨B,C,hB,hC,hbound⟩ := exists_jetState_far_collision_integral m K L M hML hΨ hs
  refine ⟨B,C,hB,hC,?_⟩
  intro F w₀ Q hQ ρ profile N s lam hreg hN A σ J i q a b t hab hbN hbt
    S hHF hsep Dq Dmask E Z hDq hDm hZ hD hscale hE hDfreq f g X Y hX hY U hU hband
  let := hreg.probability
  have hQpos : 0 < Q.side := by rw [hQ]; norm_num
  have hg := hbound F w₀ Q ρ hQpos (fun s => profile (s/N)) A N σ J i q b t S hHF hsep
    Dq Dmask E Z hDq hDm hZ hD hscale hE f g X Y (b-a) U hU
    (fun z hz => comparableLengthBand_descendants Q hQ X Y hX hY hab (hband hz))
    (by
      intro z hz
      obtain ⟨h₁,h₂⟩ := comparableLengthBand_dist_lower (hband hz)
      have hbase : (2:ℝ)^t*(2:ℝ)^(-(b:ℝ)) = (2:ℝ)^((t:ℝ)-b) := by
        rw [← Real.rpow_natCast,← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
        congr 1
      refine ⟨h₁,h₂,?_,?_⟩
      · exact hDfreq.trans (by rw [← hbase]; exact mul_le_mul_of_nonneg_left h₁ (by positivity))
      · exact hDfreq.trans (by rw [← hbase]; exact mul_le_mul_of_nonneg_left h₂ (by positivity)))
  have hnorm : (2:ℝ)^(t-b)*((2:ℝ)^N)^(4*profile ((b:ℝ)/N)) =
      (2:ℝ)^((t:ℝ)-b)*(profileModelMass profile N b)⁻¹^4 := profile_collision_scale profile N hbt
  have hd : ((m+3:ℕ):ℝ)-1 = ((m+2:ℕ):ℝ) := by push_cast; ring
  have hresult := profile_far_collision_bound hN (m+3) profile a b t lam
    (C := C*(B^K*Z⁻¹)^4) (mul_nonneg hC (pow_nonneg (mul_nonneg
      (pow_nonneg (zero_le_one.trans hB) _) (inv_nonneg.mpr hZ.le)) _))
    (Cdim := ((2*(1100*((m+3)+1))+1)^(2*(m+3)):ℕ)) (Nat.cast_nonneg _)
    (farCellPartners_regular_card hreg hQpos hab hbN X Y hX hY)
    (I := ∫⁻ z in U, ENNReal.ofReal ‖jetStateStationaryKernel f g w₀ Q ρ
      (fun s => profile (s/N)) N σ J i S Z M ((2:ℝ)^t) Ψ z‖
      ∂originalFourPointMeasure (Q.descendant X) (Q.descendant Y) ρ ρ)
    (X := PlanarFalconer.binKernelConstant *
      farCollisionMaximum w₀ Q ρ (fun s => profile (s/N)) A N σ J (i+1) q b t X Y (b-a))
    (by simpa only [hnorm,hd,mul_assoc] using hg)
  exact hresult
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
theorem norm_smul_normalizeToSphere {d : ℕ} (w₀ : Sphere d) (v : Space d) :
    ‖v‖ • (normalizeToSphere w₀ v : Space d) = v := by
  by_cases hv : v = 0
  · simp only [hv, norm_zero, zero_smul]
  · rw [normalizeToSphere_coe_of_ne w₀ hv]
    exact NormedSpace.norm_smul_normalize v
theorem sphereOscillator_normalized {d : ℕ} (w₀ : Sphere d)
    (r : ℝ) (v : Space d) (w : Sphere d) :
    sphereOscillator r v w =
      Complex.exp (Complex.I*((r*‖v‖):ℂ)*
        (inner ℝ (w:Space d) (normalizeToSphere w₀ v:Space d):ℂ)) := by
  have hi : inner ℝ (w:Space d) v =
      ‖v‖*inner ℝ (w:Space d) (normalizeToSphere w₀ v:Space d) := by
    nth_rw 1 [← norm_smul_normalizeToSphere w₀ v]
    rw [inner_smul_right]
  rw [sphereOscillator, hi]
  push_cast
  congr 1
  ring
theorem vectorSphereIntegral_eq_oscillation {d : ℕ} (w₀ : Sphere d)
    (r : ℝ) (v : Space d) (B : Sphere d → ℂ) :
    (∫ w, sphereOscillator r v w*B w ∂sphereMeasure d) =
      sphereOscillation (r*‖v‖) (normalizeToSphere w₀ v) B := by
  apply integral_congr_ae
  filter_upwards with w
  rw [sphereOscillator_normalized w₀]
  simp only [Complex.ofReal_mul]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem expandedCapTerm_spatial_kernel {d : ℕ} {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (v₁ v₂ : X → Space d) (hv₁ : Measurable v₁) (hv₂ : Measurable v₂)
    (b₁ b₂ : X → Sphere d → ℂ)
    (hb₁ : Measurable (Function.uncurry b₁)) (hb₂ : Measurable (Function.uncurry b₂))
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hbound₁ : ∀ x w, ‖b₁ x w‖ ≤ B₁) (hbound₂ : ∀ x w, ‖b₂ x w‖ ≤ B₂) :
    expandedCapTerm μ v Ψ v₁ v₂ b₁ b₂ =
      ∫ x, ∫ r,
        (∫ w, sphereOscillator r (v₁ x) w*b₁ x w ∂sphereMeasure d)*
        (∫ w, sphereOscillator r (v₂ x) w*b₂ x w ∂sphereMeasure d)
        ∂PlanarFalconer.sourceAngularShellMeasure v Ψ ∂μ := by
  have hm (u : X → Space d) (hu : Measurable u) (b : X → Sphere d → ℂ)
      (hb : Measurable (Function.uncurry b)) :
      Measurable (fun p : ℝ × X => ∫ w, sphereOscillator p.1 (u p.2) w*b p.2 w
        ∂sphereMeasure d) := by
    have hh : Measurable (fun p : (ℝ × X) × Sphere d =>
        sphereOscillator p.1.1 (u p.1.2) p.2*b p.1.2 p.2) := by
      apply Measurable.mul
      · unfold sphereOscillator
        fun_prop
      · exact hb.comp (measurable_fst.snd.prodMk measurable_snd)
    exact hh.stronglyMeasurable.integral_prod_right'.measurable
  have hbound (u : X → Space d) (b : X → Sphere d → ℂ) (C : ℝ)
      (hb : ∀ x w, ‖b x w‖ ≤ C) (r : ℝ) (x : X) :
      ‖∫ w, sphereOscillator r (u x) w*b x w ∂sphereMeasure d‖ ≤
        C*(sphereMeasure d).real univ := by
    apply norm_integral_le_of_norm_le_const
    filter_upwards with w
    simpa only [norm_mul,sphereOscillator_norm,one_mul] using hb x w
  let G : ℝ × X → ℂ := fun p =>
    (∫ w, sphereOscillator p.1 (v₁ p.2) w*b₁ p.2 w ∂sphereMeasure d)*
    (∫ w, sphereOscillator p.1 (v₂ p.2) w*b₂ p.2 w ∂sphereMeasure d)
  have hG : Measurable G := (hm v₁ hv₁ b₁ hb₁).mul (hm v₂ hv₂ b₂ hb₂)
  have hi : Integrable G ((PlanarFalconer.sourceAngularShellMeasure v Ψ).prod μ) := by
    apply Integrable.of_bound hG.aestronglyMeasurable
      ((B₁*(sphereMeasure d).real univ)*(B₂*(sphereMeasure d).real univ))
    filter_upwards with p
    exact (norm_mul _ _).le.trans (mul_le_mul (hbound v₁ b₁ B₁ hbound₁ p.1 p.2)
      (hbound v₂ b₂ B₂ hbound₂ p.1 p.2) (norm_nonneg _) (by positivity))
  calc
    _ = ∫ r, ∫ x, G (r,x) ∂μ ∂PlanarFalconer.sourceAngularShellMeasure v Ψ := by
      apply integral_congr_ae
      filter_upwards with r
      exact angular_pair_spatial_swap μ r v₁ v₂ hv₁ hv₂ b₁ b₂ hb₁ hb₂ hB₁ hB₂ hbound₁ hbound₂
    _ = _ := integral_integral_swap hi
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
theorem jetStateBound_nonneg {n : ℕ} (K : ℕ) (A : ℝ)
    (μ ν : Measure (Space (n+2))) (M P a v : ℝ) (Ψ : ℝ → ℝ) :
    0 ≤ jetStateBound K A μ ν M P a v Ψ := by
  unfold jetStateBound
  positivity
 theorem jetStateEnergy_bound {n K L : ℕ} {D : ℝ} {F G : Finset PolicyDescriptor}
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) (μ ν : Measure (Space (n+2)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {M P : ℝ} (hM : 0 < M) (hP : 0 < P)
    (a v : ℝ) (Ψ : ℝ → ℝ) [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (f : DescriptorJetSymbol n K L F D) (g : DescriptorJetSymbol n K L G D) :
    jetStateEnergy Q ρ m N σ J i S A μ ν M P a v Ψ f g ≤
      jetStateBound K A μ ν M P a v Ψ := by
  have hbase : 0 ≤ descriptorJetBound (n+2) K :=
    zero_le_one.trans (descriptorJetBound_one_le _ _)
  unfold jetStateBound
  apply independentAngularEnergy_bound a v Ψ
  · positivity
  · positivity
  · intro z
    exact endpointTransform_norm_le μ hM _ (f.value_norm_le Q ρ m N σ J i S hF hA) z.1 z.2
  · intro z
    exact endpointTransform_norm_le ν hP _ (g.value_norm_le Q ρ m N σ J i S hG hA) z.1 z.2
 theorem jetStateValues_bddAbove {n K L : ℕ} {D : ℝ} {F G : Finset PolicyDescriptor}
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) (μ ν : Measure (Space (n+2)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {M P : ℝ} (hM : 0 < M) (hP : 0 < P)
    (a v : ℝ) (Ψ : ℝ → ℝ) [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)] :
    BddAbove (jetStateValues n K L D F G Q ρ m N σ J i S A μ ν M P a v Ψ) := by
  refine ⟨jetStateBound K A μ ν M P a v Ψ,?_⟩
  intro h hh
  rcases hh with rfl | ⟨f,g,rfl⟩
  · exact jetStateBound_nonneg K A μ ν M P a v Ψ
  · exact jetStateEnergy_bound Q ρ m N σ J i S hF hG hA μ ν hM hP a v Ψ f g
 theorem jetStateEnergy_le_envelope {n K L : ℕ} {D : ℝ} {F G : Finset PolicyDescriptor}
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) (μ ν : Measure (Space (n+2)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {M P : ℝ} (hM : 0 < M) (hP : 0 < P)
    (a v : ℝ) (Ψ : ℝ → ℝ) [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (f : DescriptorJetSymbol n K L F D) (g : DescriptorJetSymbol n K L G D) :
    jetStateEnergy Q ρ m N σ J i S A μ ν M P a v Ψ f g ≤
      jetStateEnvelope n K L D F G Q ρ m N σ J i S A μ ν M P a v Ψ :=
  le_csSup (jetStateValues_bddAbove Q ρ m N σ J i S hF hG hA μ ν hM hP a v Ψ)
    (Or.inr ⟨f,g,rfl⟩)
 theorem jetStateEnvelope_remove_reached {n K L : ℕ} {D : ℝ} (F : Finset PolicyDescriptor)
    (Q : DyadicCube (n+2)) (hQ : 0 < Q.side) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) (X Y : List (Fin (n+2) → Bool))
    (μ ν : Measure (Space (n+2))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)] :
    jetStateEnvelope n K L D F F Q ρ m N σ J i S A
      (μ.restrict (Q.descendant X).carrier) (ν.restrict (Q.descendant Y).carrier) M P a v Ψ ≤
    ((descriptorJetBound (n+2) K)^K)^2 * ((descriptorJetBound (n+2) K)^K)^2 *
      jetStateEnvelope n K L D
        (F.filter (fun b => X.length < descriptorAnchor b))
        (F.filter (fun b => Y.length < descriptorAnchor b))
        Q ρ m N σ J i S A
        (μ.restrict (Q.descendant X).carrier) (ν.restrict (Q.descendant Y).carrier) M P a v Ψ := by
  have hFX : ∀ b ∈ F.filter (fun b => X.length < descriptorAnchor b),
      ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z :=
    fun b hb => hF b (Finset.mem_filter.mp hb).1
  have hFY : ∀ b ∈ F.filter (fun b => Y.length < descriptorAnchor b),
      ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z :=
    fun b hb => hF b (Finset.mem_filter.mp hb).1
  apply csSup_le (show (jetStateValues n K L D F F Q ρ m N σ J i S A
    (μ.restrict (Q.descendant X).carrier) (ν.restrict (Q.descendant Y).carrier) M P a v Ψ).Nonempty
    from ⟨0,Or.inl rfl⟩)
  intro h hh
  rcases hh with rfl | ⟨f,g,rfl⟩
  · have hzero : 0 ≤ jetStateEnvelope n K L D _ _ Q ρ m N σ J i S A
        (μ.restrict (Q.descendant X).carrier) (ν.restrict (Q.descendant Y).carrier) M P a v Ψ :=
      le_csSup (jetStateValues_bddAbove Q ρ m N σ J i S hFX hFY hA _ _ hM hP a v Ψ)
        (Or.inl rfl)
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hzero
  · exact (f.energy_remove_reached g Q hQ ρ m N σ J i S hF hA X Y μ ν hM hP a v Ψ).trans
      (mul_le_mul_of_nonneg_left
        (jetStateEnergy_le_envelope Q ρ m N σ J i S hFX hFY hA _ _ hM hP a v Ψ _ _)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem weighted_endpoint_cross_integrable {d : ℕ} (v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (η θ : Sphere d → ℝ) (U U' V V' : ℝ × Sphere d → ℂ)
    (hη : Measurable η) (hθ : Measurable θ)
    (hU : Measurable U) (hU' : Measurable U') (hV : Measurable V) (hV' : Measurable V')
    (hηnorm : ∀ w, |η w| ≤ 1) (hθnorm : ∀ w, |θ w| ≤ 1)
    {B₁ B₂ B₃ B₄ : ℝ} (hB₁ : ∀ z, ‖U z‖ ≤ B₁) (hB₂ : ∀ z, ‖U' z‖ ≤ B₂)
    (hB₃ : ∀ z, ‖V z‖ ≤ B₃) (hB₄ : ∀ z, ‖V' z‖ ≤ B₄) :
    Integrable (fun z : ℝ × (Sphere d × Sphere d) =>
      ((η z.2.1 : ℂ)*(θ z.2.2 : ℂ))*
        ((U (z.1,z.2.1)*V (z.1,z.2.2))*star (U' (z.1,z.2.1)*V' (z.1,z.2.2))))
      (angularProductMeasure d v Ψ) := by
  have hp₁ : Measurable (fun z : ℝ × (Sphere d × Sphere d) => (z.1,z.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hp₂ : Measurable (fun z : ℝ × (Sphere d × Sphere d) => (z.1,z.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have hUV := (hU.comp hp₁).mul (hV.comp hp₂)
  have hUV' := (hU'.comp hp₁).mul (hV'.comp hp₂)
  have hweight : Measurable (fun z : ℝ × (Sphere d × Sphere d) =>
      (η z.2.1 : ℂ)*(θ z.2.2 : ℂ)) :=
    (Complex.measurable_ofReal.comp (hη.comp measurable_snd.fst)).mul
      (Complex.measurable_ofReal.comp (hθ.comp measurable_snd.snd))
  apply Integrable.of_bound (hweight.mul
    (hUV.mul (Complex.continuous_conj.measurable.comp hUV'))).aestronglyMeasurable
    ((B₁*B₃)*(B₂*B₄))
  filter_upwards with z
  change ‖((η z.2.1 : ℂ)*(θ z.2.2 : ℂ))*
    ((U (z.1,z.2.1)*V (z.1,z.2.2))*star (U' (z.1,z.2.1)*V' (z.1,z.2.2)))‖ ≤ _
  have hw : |η z.2.1| * |θ z.2.2| ≤ 1 :=
    (mul_le_mul (hηnorm _) (hθnorm _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hp : ‖U (z.1,z.2.1)‖*‖V (z.1,z.2.2)‖ ≤ B₁*B₃ :=
    mul_le_mul (hB₁ (z.1,z.2.1)) (hB₃ (z.1,z.2.2)) (norm_nonneg _)
      ((norm_nonneg (U (z.1,z.2.1))).trans (hB₁ (z.1,z.2.1)))
  have hp' : ‖U' (z.1,z.2.1)‖*‖V' (z.1,z.2.2)‖ ≤ B₂*B₄ :=
    mul_le_mul (hB₂ (z.1,z.2.1)) (hB₄ (z.1,z.2.2)) (norm_nonneg _)
      ((norm_nonneg (U' (z.1,z.2.1))).trans (hB₂ (z.1,z.2.1)))
  have hpp := mul_le_mul hp hp' (by positivity : 0 ≤ ‖U' (z.1,z.2.1)‖*‖V' (z.1,z.2.2)‖)
    ((by positivity : 0 ≤ ‖U (z.1,z.2.1)‖*‖V (z.1,z.2.2)‖).trans hp)
  simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul hw hpp (by positivity) zero_le_one).trans_eq (one_mul _)
theorem endpointCapCrossTerm_integrable {d : ℕ}
    (μ μ' ν ν' : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (M M' P P' v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (hM : 0 < M) (hM' : 0 < M') (hP : 0 < P) (hP' : 0 < P')
    (b b' c c' : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hb' : Measurable (Function.uncurry b'))
    (hc : Measurable (Function.uncurry c)) (hc' : Measurable (Function.uncurry c'))
    (η θ : Sphere d → ℝ) (hη : Measurable η) (hθ : Measurable θ)
    (hηnorm : ∀ w, |η w| ≤ 1) (hθnorm : ∀ w, |θ w| ≤ 1)
    {B : ℝ} (_hB : 0 ≤ B)
    (hbB : ∀ x w, ‖b x w‖ ≤ B) (hb'B : ∀ x w, ‖b' x w‖ ≤ B)
    (hcB : ∀ x w, ‖c x w‖ ≤ B) (hc'B : ∀ x w, ‖c' x w‖ ≤ B) :
    Integrable (fun z : ℝ × (Sphere d × Sphere d) => ((η z.2.1 : ℂ)*(θ z.2.2 : ℂ))*
        ((endpointTransform μ M b z.1 z.2.1*endpointTransform ν P c z.1 z.2.2)*
          star (endpointTransform μ' M' b' z.1 z.2.1*endpointTransform ν' P' c' z.1 z.2.2))
) (angularProductMeasure d v Ψ) := by
  exact weighted_endpoint_cross_integrable v Ψ η θ
    (fun z => endpointTransform μ M b z.1 z.2)
    (fun z => endpointTransform μ' M' b' z.1 z.2)
    (fun z => endpointTransform ν P c z.1 z.2)
    (fun z => endpointTransform ν' P' c' z.1 z.2)
    hη hθ (measurable_endpointTransform μ M b hb)
    (measurable_endpointTransform μ' M' b' hb')
    (measurable_endpointTransform ν P c hc)
    (measurable_endpointTransform ν' P' c' hc') hηnorm hθnorm
    (fun z => endpointTransform_norm_le μ hM b hbB z.1 z.2)
    (fun z => endpointTransform_norm_le μ' hM' b' hb'B z.1 z.2)
    (fun z => endpointTransform_norm_le ν hP c hcB z.1 z.2)
    (fun z => endpointTransform_norm_le ν' hP' c' hc'B z.1 z.2)
theorem endpointCapCrossTerm_product_integral {d : ℕ}
    (μ μ' ν ν' : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (M M' P P' v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (hM : 0 < M) (hM' : 0 < M') (hP : 0 < P) (hP' : 0 < P')
    (b b' c c' : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hb' : Measurable (Function.uncurry b'))
    (hc : Measurable (Function.uncurry c)) (hc' : Measurable (Function.uncurry c'))
    (η θ : Sphere d → ℝ) (hη : Measurable η) (hθ : Measurable θ)
    (hηnorm : ∀ w, |η w| ≤ 1) (hθnorm : ∀ w, |θ w| ≤ 1)
    {B : ℝ} (hB : 0 ≤ B)
    (hbB : ∀ x w, ‖b x w‖ ≤ B) (hb'B : ∀ x w, ‖b' x w‖ ≤ B)
    (hcB : ∀ x w, ‖c x w‖ ≤ B) (hc'B : ∀ x w, ‖c' x w‖ ≤ B) :
    endpointCapCrossTerm μ μ' ν ν' M M' P P' v Ψ b b' c c' η θ =
      ∫ z, ((η z.2.1 : ℂ)*(θ z.2.2 : ℂ))*
        ((endpointTransform μ M b z.1 z.2.1*endpointTransform ν P c z.1 z.2.2)*
          star (endpointTransform μ' M' b' z.1 z.2.1*endpointTransform ν' P' c' z.1 z.2.2))
        ∂angularProductMeasure d v Ψ := by
  exact (integral_prod _ (endpointCapCrossTerm_integrable μ μ' ν ν' M M' P P' v Ψ
    hM hM' hP hP' b b' c c' hb hb' hc hc' η θ hη hθ hηnorm hθnorm
    hB hbB hb'B hcB hc'B)).symm
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem dyadicCapIntegrand_integrable {d : ℕ} (Q₁ Q₂ : DyadicCube d)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (M₁ M₂ v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    (η θ : Sphere d → ℝ) (hη : Measurable η) (hθ : Measurable θ)
    (hηnorm : ∀ w, |η w| ≤ 1) (hθnorm : ∀ w, |θ w| ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B) (hcB : ∀ x w, ‖c x w‖ ≤ B)
    (row col : List (Fin d → Bool) × List (Fin d → Bool)) :
    Integrable (dyadicCapIntegrand Q₁ Q₂ μ ν M₁ M₂ b c η θ row col)
      (angularProductMeasure d v Ψ) := by
  unfold dyadicCapIntegrand
  simpa only [dyadicCapIntegrand,dyadicPairTransform,Complex.real_smul,Complex.ofReal_mul] using
    endpointCapCrossTerm_integrable (μ.restrict (Q₁.descendant row.1).carrier)
      (μ.restrict (Q₁.descendant col.1).carrier) (ν.restrict (Q₂.descendant row.2).carrier)
      (ν.restrict (Q₂.descendant col.2).carrier) M₁ M₁ M₂ M₂ v Ψ
      hM₁ hM₁ hM₂ hM₂ b b c c hb hb hc hc η θ hη hθ hηnorm hθnorm hB hbB hbB hcB hcB
theorem integral_dyadicCapIntegrand {d : ℕ} (Q₁ Q₂ : DyadicCube d)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (M₁ M₂ v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    (η θ : Sphere d → ℝ) (hη : Measurable η) (hθ : Measurable θ)
    (hηnorm : ∀ w, |η w| ≤ 1) (hθnorm : ∀ w, |θ w| ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B) (hcB : ∀ x w, ‖c x w‖ ≤ B)
    (row col : List (Fin d → Bool) × List (Fin d → Bool)) :
    (∫ z, dyadicCapIntegrand Q₁ Q₂ μ ν M₁ M₂ b c η θ row col z
      ∂angularProductMeasure d v Ψ) =
    endpointCapCrossTerm (μ.restrict (Q₁.descendant row.1).carrier)
      (μ.restrict (Q₁.descendant col.1).carrier) (ν.restrict (Q₂.descendant row.2).carrier)
      (ν.restrict (Q₂.descendant col.2).carrier) M₁ M₁ M₂ M₂ v Ψ b b c c η θ := by
  simpa only [dyadicCapIntegrand,dyadicPairTransform,Complex.real_smul,Complex.ofReal_mul] using
    (endpointCapCrossTerm_product_integral (μ.restrict (Q₁.descendant row.1).carrier)
      (μ.restrict (Q₁.descendant col.1).carrier) (ν.restrict (Q₂.descendant row.2).carrier)
      (ν.restrict (Q₂.descendant col.2).carrier) M₁ M₁ M₂ M₂ v Ψ
      hM₁ hM₁ hM₂ hM₂ b b c c hb hb hc hc η θ hη hθ hηnorm hθnorm hB hbB hbB hcB hcB).symm
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem endpoint_cross_original_kernel {d : ℕ}
    (μ μ' ν ν' : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B) (hcB : ∀ x w, ‖c x w‖ ≤ B) :
    (∫ z, (endpointTransform μ M b z.1 z.2.1 * endpointTransform ν P c z.1 z.2.2) *
      star (endpointTransform μ' M b z.1 z.2.1 * endpointTransform ν' P c z.1 z.2.2)
      ∂angularProductMeasure d v Ψ) =
    ((M⁻¹*M⁻¹)*(P⁻¹*P⁻¹)) •
      ∫ z : (Space d × Space d) × (Space d × Space d), ∫ r,
        (∫ w, sphereOscillator r (z.1.1-z.1.2) w*(b z.1.1 w*star (b z.1.2 w))
          ∂sphereMeasure d)*
        (∫ w, sphereOscillator r (z.2.1-z.2.2) w*(c z.2.1 w*star (c z.2.2 w))
          ∂sphereMeasure d)
        ∂PlanarFalconer.sourceAngularShellMeasure v Ψ ∂(μ.prod μ').prod (ν.prod ν') := by
  have he := endpointCapCrossTerm_product_integral μ μ' ν ν' M M P P v Ψ
    hM hM hP hP b b c c hb hb hc hc (fun _ => 1) (fun _ => 1)
    measurable_const measurable_const (by intro; norm_num) (by intro; norm_num)
    hB hbB hbB hcB hcB
  simp only [Complex.ofReal_one,one_mul] at he
  rw [← he,endpointCapCrossTerm_four_point]
  let b₁ : ((Space d × Space d) × (Space d × Space d)) →
      Sphere d → ℂ := fun z w => b z.1.1 w*star (b z.1.2 w)
  let b₂ : ((Space d × Space d) × (Space d × Space d)) →
      Sphere d → ℂ := fun z w => c z.2.1 w*star (c z.2.2 w)
  have hb₁ : Measurable (Function.uncurry b₁) :=
    (hb.comp (measurable_fst.fst.fst.prodMk measurable_snd)).mul
      (Complex.continuous_conj.measurable.comp
        (hb.comp (measurable_fst.fst.snd.prodMk measurable_snd)))
  have hb₂ : Measurable (Function.uncurry b₂) :=
    (hc.comp (measurable_fst.snd.fst.prodMk measurable_snd)).mul
      (Complex.continuous_conj.measurable.comp
        (hc.comp (measurable_fst.snd.snd.prodMk measurable_snd)))
  have hbound₁ (z) (w) : ‖b₁ z w‖ ≤ B^2 := by
    simpa only [b₁,norm_mul,norm_star,pow_two] using
      mul_le_mul (hbB z.1.1 w) (hbB z.1.2 w) (norm_nonneg _) hB
  have hbound₂ (z) (w) : ‖b₂ z w‖ ≤ B^2 := by
    simpa only [b₂,norm_mul,norm_star,pow_two] using
      mul_le_mul (hcB z.2.1 w) (hcB z.2.2 w) (norm_nonneg _) hB
  have h₁ : (fun z w => capPairAmplitude (fun _ => 1) b b z.1 w) = b₁ := by
    funext z w; simp only [capPairAmplitude,Complex.ofReal_one,one_mul,b₁]
  have h₂ : (fun z w => capPairAmplitude (fun _ => 1) c c z.2 w) = b₂ := by
    funext z w; simp only [capPairAmplitude,Complex.ofReal_one,one_mul,b₂]
  rw [h₁,h₂,expandedCapTerm_spatial_kernel _ v Ψ _ _ (by fun_prop) (by fun_prop)
    b₁ b₂ hb₁ hb₂ (sq_nonneg _) (sq_nonneg _) hbound₁ hbound₂]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
theorem jetState_cross_original_kernel {m K L : ℕ} {Dq : ℝ}
    {F G : Finset PolicyDescriptor}
    (f : DescriptorJetSymbol (m+1) K L F Dq) (g : DescriptorJetSymbol (m+1) K L G Dq)
    (w₀ : Sphere (m+3)) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
    (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A)
    (μ μ' ν ν' : Measure (Space (m+3)))
    [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)] :
    (∫ z, (endpointTransform μ M (f.value Q ρ profile N σ J i S A) z.1 z.2.1 *
          endpointTransform ν P (g.value Q ρ profile N σ J i S A) z.1 z.2.2) *
        star (endpointTransform μ' M (f.value Q ρ profile N σ J i S A) z.1 z.2.1 *
          endpointTransform ν' P (g.value Q ρ profile N σ J i S A) z.1 z.2.2)
      ∂angularProductMeasure (m+3) v Ψ) =
      ((M⁻¹*M⁻¹)*(P⁻¹*P⁻¹)) •
        ∫ z, jetStateOriginalKernel f g w₀ Q ρ profile N σ J i S A A v Ψ z
          ∂(μ.prod μ').prod (ν.prod ν') := by
  have hB : 0 ≤ (descriptorJetBound (m+3) K)^K*A⁻¹ := mul_nonneg
    (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _) (inv_nonneg.mpr hA.le)
  have h := endpoint_cross_original_kernel μ μ' ν ν' hM hP v Ψ
    (f.value Q ρ profile N σ J i S A) (g.value Q ρ profile N σ J i S A)
    (f.value_measurable Q ρ profile N σ J i S A)
    (g.value_measurable Q ρ profile N σ J i S A) hB
    (f.value_norm_le Q ρ profile N σ J i S hF hA)
    (g.value_norm_le Q ρ profile N σ J i S hG hA)
  apply h.trans
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  unfold jetStateOriginalKernel
  apply integral_congr_ae
  filter_upwards with r
  rw [vectorSphereIntegral_eq_oscillation w₀,vectorSphereIntegral_eq_oscillation w₀,
    dist_eq_norm,dist_eq_norm]
theorem dyadic_jetState_original_kernel {m K L : ℕ} {Dq : ℝ}
    {F G : Finset PolicyDescriptor}
    (f : DescriptorJetSymbol (m+1) K L F Dq) (g : DescriptorJetSymbol (m+1) K L G Dq)
    (w₀ : Sphere (m+3)) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
    [IsFiniteMeasure ρ] (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) (P₁ P₂ : DyadicCube (m+3))
    {M : ℝ} (hM : 0 < M) (v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (row col : List (Fin (m+3) → Bool) × List (Fin (m+3) → Bool)) :
    (∫ z, dyadicPairTransform P₁ P₂ ρ ρ M M
        (f.value Q ρ profile N σ J i S A) (g.value Q ρ profile N σ J i S A) row z *
      star (dyadicPairTransform P₁ P₂ ρ ρ M M
        (f.value Q ρ profile N σ J i S A) (g.value Q ρ profile N σ J i S A) col z)
      ∂angularProductMeasure (m+3) v Ψ) =
      ((M⁻¹*M⁻¹)*(M⁻¹*M⁻¹)) •
        ∫ z, jetStateOriginalKernel f g w₀ Q ρ profile N σ J i S A A v Ψ z
          ∂fourPointChildMeasure P₁ P₂ ρ ρ (row.1,col.1) (row.2,col.2) :=
  jetState_cross_original_kernel f g w₀ Q ρ profile N σ J i S hF hG hA
    _ _ _ _ hM hM v Ψ
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
private theorem integral_selected_sum {X ι : Type} [MeasurableSpace X]
    (μ : Measure X) (S : Finset ι) (G : ι → ι → Prop) (F : ι → ι → X → ℂ)
    (hF : ∀ i ∈ S, ∀ j ∈ S, Integrable (F i j) μ) :
    (∫ x, ∑ i ∈ S, ∑ j ∈ S, if G i j then F i j x else 0 ∂μ) =
      ∑ i ∈ S, ∑ j ∈ S, if G i j then (∫ x, F i j x ∂μ) else 0 := by
  have hi (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      Integrable (fun x => if G i j then F i j x else 0) μ := by
    by_cases h : G i j
    · simpa only [if_pos h] using hF i hi j hj
    · simp only [if_neg h]; exact integrable_zero _ _ _
  rw [integral_finsetSum _ (fun i h => integrable_finsetSum _ (hi i h))]
  apply Finset.sum_congr rfl
  intro i h
  rw [integral_finsetSum _ (hi i h)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : G i j <;> simp only [h,ite_true,ite_false,integral_zero]
theorem norm_integral_near_far {X ι : Type} [MeasurableSpace X]
    (μ : Measure X) (S : Finset ι) (G : ι → ι → Prop) (F : ι → ι → X → ℂ)
    (hF : ∀ i ∈ S, ∀ j ∈ S, Integrable (F i j) μ) :
    ‖∫ x, ∑ i ∈ S, ∑ j ∈ S, F i j x ∂μ‖ ≤
      ‖∫ x, ∑ i ∈ S, ∑ j ∈ S, if G i j then F i j x else 0 ∂μ‖ +
        ∑ i ∈ S, ∑ j ∈ S, if G i j then 0 else ‖∫ x, F i j x ∂μ‖ := by
  have hfull : (∫ x, ∑ i ∈ S, ∑ j ∈ S, F i j x ∂μ) =
      ∑ i ∈ S, ∑ j ∈ S, ∫ x, F i j x ∂μ := by
    rw [integral_finsetSum _ (fun i hi => integrable_finsetSum _ (hF i hi))]
    apply Finset.sum_congr rfl
    intro i hi
    exact integral_finsetSum _ (hF i hi)
  rw [hfull,integral_selected_sum μ S G F hF]
  have hsplit : (∑ i ∈ S, ∑ j ∈ S, ∫ x, F i j x ∂μ) =
      (∑ i ∈ S, ∑ j ∈ S, if G i j then (∫ x, F i j x ∂μ) else 0) +
      (∑ i ∈ S, ∑ j ∈ S, if G i j then 0 else (∫ x, F i j x ∂μ)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : G i j <;> simp only [h,ite_true,ite_false,zero_add,add_zero]
  rw [hsplit]
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  by_cases h : G i j <;> simp only [h,ite_true,ite_false,norm_zero,le_refl]
 theorem profile_energy_near_far {d : ℕ} (P₁ P₂ : DyadicCube d)
    (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (profile : ℝ → ℝ) (N a h : ℕ) (v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B) (hcB : ∀ x w, ‖c x w‖ ≤ B) :
    independentAngularEnergy a v Ψ
      (fun z => endpointTransform (ρ.restrict P₁.carrier) (profileModelMass profile N a) b z.1 z.2)
      (fun z => endpointTransform (ρ.restrict P₂.carrier) (profileModelMass profile N a) c z.1 z.2) ≤
    profileNearEnergy P₁ P₂ ρ profile N a h v Ψ b c +
      ((profileModelMass profile N h/profileModelMass profile N a)^4*
        (2:ℝ)^((d:ℝ)*(v-a))) *
        ∑ row ∈ P₁.occupiedPaths ρ (h-a) ×ˢ P₂.occupiedPaths ρ (h-a),
          ∑ col ∈ P₁.occupiedPaths ρ (h-a) ×ˢ P₂.occupiedPaths ρ (h-a),
            if nearDyadicEdge P₁ P₂ (10*((d:ℝ)+1)/(2:ℝ)^h) row col then 0 else
              ‖∫ z, dyadicPairTransform P₁ P₂ ρ ρ (profileModelMass profile N h)
                  (profileModelMass profile N h) b c row z *
                star (dyadicPairTransform P₁ P₂ ρ ρ (profileModelMass profile N h)
                  (profileModelMass profile N h) b c col z)
                ∂angularProductMeasure d v Ψ‖ := by
  have hMa : 0 < profileModelMass profile N a := by unfold profileModelMass; positivity
  have hMh : 0 < profileModelMass profile N h := by unfold profileModelMass; positivity
  let F := fun row col z => dyadicPairTransform P₁ P₂ ρ ρ (profileModelMass profile N h)
      (profileModelMass profile N h) b c row z *
    star (dyadicPairTransform P₁ P₂ ρ ρ (profileModelMass profile N h)
      (profileModelMass profile N h) b c col z)
  have hi (row col) : Integrable (F row col) (angularProductMeasure d v Ψ) := by
    have hcross :=
      dyadicCapIntegrand_integrable P₁ P₂ ρ ρ (profileModelMass profile N h)
        (profileModelMass profile N h) v Ψ hMh hMh b c hb hc (fun _ => 1) (fun _ => 1)
        measurable_const measurable_const (by intro; norm_num) (by intro; norm_num) hB hbB hcB row col
    have heq : dyadicCapIntegrand P₁ P₂ ρ ρ (profileModelMass profile N h)
        (profileModelMass profile N h) b c (fun _ => 1) (fun _ => 1) row col = F row col := by
      funext z
      simp only [dyadicCapIntegrand,one_mul,one_smul]
      rfl
    rwa [heq] at hcross
  have he := independentAngularEnergy_dyadic_expansion P₁ P₂ ρ ρ (h-a) a v Ψ
    (profileModelMass profile N a) (profileModelMass profile N a)
    (profileModelMass profile N h) (profileModelMass profile N h) hMa hMa
    hMh.ne' hMh.ne' b c hb hc hB hB hbB hcB
  have hp : ((profileModelMass profile N h/profileModelMass profile N a)*
      (profileModelMass profile N h/profileModelMass profile N a))^2 =
      (profileModelMass profile N h/profileModelMass profile N a)^4 := by ring
  rw [hp] at he
  rw [he]
  have hs := norm_integral_near_far (angularProductMeasure d v Ψ)
    (P₁.occupiedPaths ρ (h-a) ×ˢ P₂.occupiedPaths ρ (h-a))
    (nearDyadicEdge P₁ P₂ (10*((d:ℝ)+1)/(2:ℝ)^h)) F (fun i _ j _ => hi i j)
  have hb := mul_le_mul_of_nonneg_left hs (show 0 ≤
      (profileModelMass profile N h/profileModelMass profile N a)^4*
        (2:ℝ)^((d:ℝ)*(v-a)) by positivity)
  simpa only [profileNearEnergy,F,mul_add,mul_assoc,mul_left_comm,mul_comm] using hb
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem capIncidence_witness {d : ℕ} (ρ : Measure (Space d))
    (η : Sphere d → ℝ) (b : Space d → Sphere d → ℂ)
    (hη : ∀ w, 0 ≤ η w) (P : Space d → Prop)
    (hP : ∀ᵐ x ∂ρ, P x) (hinc : 0 < capIncidence ρ η b) :
    ∃ x w, P x ∧ 0 < η w ∧ b x w ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_ne_zero_of_integral_ne_zero hinc.ne'
  have hηne : η w ≠ 0 := left_ne_zero_of_mul hw
  have hxne : (∫ x, ‖b x w‖^2 ∂ρ) ≠ 0 := right_ne_zero_of_mul hw
  obtain ⟨x, hx, hPx⟩ :=
    ((frequently_ae_ne_zero_of_integral_ne_zero hxne).and_eventually hP).exists
  refine ⟨x,w,hPx,lt_of_le_of_ne (hη w) (Ne.symm hηne),?_⟩
  intro hb
  exact hx (by simp [hb])
theorem endpoint_square_integrable {d : ℕ} (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (b : Space d → Sphere d → ℂ) (hb : Measurable (Function.uncurry b))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x w, ‖b x w‖ ≤ C) (w : Sphere d) :
    Integrable (fun x => ‖b x w‖^2) ρ := by
  apply Integrable.of_bound
    ((hb.comp (measurable_id.prodMk measurable_const)).norm.pow_const 2).aestronglyMeasurable (C^2)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) hC).mpr (hbound x w)
theorem endpoint_square_le {d : ℕ} (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (b : Space d → Sphere d → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x w, ‖b x w‖ ≤ C) (w : Sphere d) :
    (∫ x, ‖b x w‖^2 ∂ρ) ≤ C^2 * ρ.real univ := by
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) hC).mpr (hbound x w)
theorem capIncidence_zero_transform {d : ℕ} (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (η : Sphere d → ℝ) (hηm : Measurable η) (hη : ∀ w, 0 ≤ η w)
    (b : Space d → Sphere d → ℂ) (hb : Measurable (Function.uncurry b))
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hηB : ∀ w, η w ≤ B) (hbound : ∀ x w, ‖b x w‖ ≤ C)
    (hzero : capIncidence ρ η b = 0) (M : ℝ) :
    ∀ᵐ w ∂sphereMeasure d, 0 < η w → ∀ r, endpointTransform ρ M b r w = 0 := by
  have hinner (w : Sphere d) : 0 ≤ ∫ x, ‖b x w‖^2 ∂ρ :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hnonneg (w : Sphere d) : 0 ≤ η w * (∫ x, ‖b x w‖^2 ∂ρ) :=
    mul_nonneg (hη w) (hinner w)
  have hm : Measurable (fun w => η w * (∫ x, ‖b x w‖^2 ∂ρ)) :=
    hηm.mul ((hb.norm.pow_const 2).stronglyMeasurable.integral_prod_left.measurable)
  have hi : Integrable (fun w => η w * (∫ x, ‖b x w‖^2 ∂ρ)) (sphereMeasure d) := by
    apply Integrable.of_bound hm.aestronglyMeasurable (B * (C^2 * ρ.real univ))
    filter_upwards with w
    change ‖η w * (∫ x, ‖b x w‖^2 ∂ρ)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg w)]
    exact mul_le_mul (hηB w) (endpoint_square_le ρ b hC hbound w) (hinner w) hB
  have hnull := (integral_eq_zero_iff_of_nonneg hnonneg hi).mp hzero
  filter_upwards [hnull] with w hw
  intro hwpos
  have hsq : (∫ x, ‖b x w‖^2 ∂ρ) = 0 := (mul_eq_zero.mp hw).resolve_left hwpos.ne'
  have hbx := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖b x w‖)
    (endpoint_square_integrable ρ b hb hC hbound w)).mp hsq
  intro r
  unfold endpointTransform
  suffices hh : (∫ x, Complex.exp (Complex.I * (r : ℂ) *
      (inner ℝ (w : Space d) x : ℂ)) * b x w ∂ρ) = 0 by rw [hh, smul_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [hbx] with x hx
  change ‖b x w‖^2 = 0 at hx
  have hz : b x w = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (b x w)])
  simp [hz]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem retainedDyadicEdge_symm {d : ℕ} (Q₁ Q₂ : DyadicCube d) (w₁ w₂ : Space d) (τ : ℝ)
    (row col : List (Fin d → Bool) × List (Fin d → Bool)) :
    retainedDyadicEdge Q₁ Q₂ w₁ w₂ τ row col ↔ retainedDyadicEdge Q₁ Q₂ w₁ w₂ τ col row := by
  have hn (x y : Space d) : x-y = -(y-x) := by abel
  simp only [retainedDyadicEdge, hn (Q₁.descendant row.1).center,
    hn (Q₂.descendant row.2).center, perpendicularPart_neg, norm_neg,
    inner_neg_right, ← neg_add, abs_neg]
theorem retainedDyadicEdge_iff_grid {d n : ℕ} (Q₁ Q₂ : DyadicCube d)
    (hside : Q₂.side = Q₁.side) (w₁ w₂ : Space d) (τ : ℝ)
    (row col : List (Fin d → Bool) × List (Fin d → Bool))
    (hr₁ : row.1.length = n) (hr₂ : row.2.length = n)
    (hc₁ : col.1.length = n) (hc₂ : col.2.length = n) :
    retainedDyadicEdge Q₁ Q₂ w₁ w₂ τ row col ↔
      retainedGridEdge ((2 : ℝ)^n/Q₁.side) w₁ w₂ τ
        (dyadicCode row.1, dyadicCode row.2) (dyadicCode col.1, dyadicCode col.2) := by
  unfold retainedDyadicEdge retainedGridEdge
  rw [Q₁.center_sub_eq_grid_sub col.1 row.1 hc₁ hr₁,
    Q₂.center_sub_eq_grid_sub col.2 row.2 hc₂ hr₂, hside]
private theorem dyadic_candidate_grid_bound {d n C : ℕ} (Q : DyadicCube d)
    (A : Finset (List (Fin d → Bool))) (hA : ∀ p ∈ A, p.length = n)
    (w : Space d) (τ : ℝ) (a : List (Fin d → Bool)) (ha : a.length = n)
    (hb : (A.filter (fun p => ‖perpendicularPart w
      ((Q.descendant p).center - (Q.descendant a).center)‖ ≤ τ)).card ≤ C) :
    ((A.image dyadicCode).filter (fun z => ‖perpendicularPart w
      (scaledGridPoint ((2 : ℝ)^n/Q.side) z -
        scaledGridPoint ((2 : ℝ)^n/Q.side) (dyadicCode a))‖ ≤ τ)).card ≤ C := by
  classical
  rw [Finset.filter_image]
  apply Finset.card_image_le.trans
  have heq : A.filter (fun p => ‖perpendicularPart w
      (scaledGridPoint ((2 : ℝ)^n/Q.side) (dyadicCode p) -
        scaledGridPoint ((2 : ℝ)^n/Q.side) (dyadicCode a))‖ ≤ τ) =
      A.filter (fun p => ‖perpendicularPart w
        ((Q.descendant p).center - (Q.descendant a).center)‖ ≤ τ) := by
    apply Finset.filter_congr
    intro p hp
    rw [Q.center_sub_eq_grid_sub p a (hA p hp) ha]
  rwa [heq]
theorem retainedDyadic_degree {d n L C₁ C₂ : ℕ} (Q₁ Q₂ : DyadicCube d)
    (hQ : 0 < Q₁.side) (hside : Q₂.side = Q₁.side)
    (A B : Finset (List (Fin d → Bool)))
    (hA : ∀ p ∈ A, p.length = n) (hB : ∀ p ∈ B, p.length = n)
    (w₁ w₂ : Space d) (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) (τ : ℝ)
    (hL : 4*τ*((2 : ℝ)^n/Q₁.side) ≤ L)
    (row : List (Fin d → Bool) × List (Fin d → Bool)) (hr : row ∈ A ×ˢ B)
    (h₁ : (A.filter (fun p => ‖perpendicularPart w₁
      ((Q₁.descendant p).center - (Q₁.descendant row.1).center)‖ ≤ τ)).card ≤ C₁)
    (h₂ : (B.filter (fun p => ‖perpendicularPart w₂
      ((Q₂.descendant p).center - (Q₂.descendant row.2).center)‖ ≤ τ)).card ≤ C₂) :
    ((A ×ˢ B).filter (retainedDyadicEdge Q₁ Q₂ w₁ w₂ τ row)).card ≤
      (2*L+1)^d * min C₁ C₂ := by
  classical
  let s := (2 : ℝ)^n/Q₁.side
  let code := fun a : List (Fin d → Bool) × List (Fin d → Bool) =>
    (dyadicCode a.1, dyadicCode a.2)
  have hrA := (Finset.mem_product.mp hr).1
  have hrB := (Finset.mem_product.mp hr).2
  have hc₁ := dyadic_candidate_grid_bound Q₁ A hA w₁ τ row.1 (hA _ hrA) h₁
  have hc₂ := dyadic_candidate_grid_bound Q₂ B hB w₂ τ row.2 (hB _ hrB) h₂
  rw [hside] at hc₂
  have hgrid := retainedGrid_degree_min (show 0 < s by dsimp [s]; positivity) hL
    (A.image dyadicCode) (B.image dyadicCode) w₁ w₂ hw₁ hw₂ (code row) hc₁ hc₂
  apply le_trans _ hgrid
  apply Finset.card_le_card_of_injOn code
  · intro col hcol
    obtain ⟨hcol, hedge⟩ := Finset.mem_filter.mp hcol
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hcol
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨col.1,ha,rfl⟩,
      Finset.mem_image.mpr ⟨col.2,hb,rfl⟩⟩, ?_⟩
    exact (retainedDyadicEdge_iff_grid Q₁ Q₂ hside w₁ w₂ τ row col
      (hA _ hrA) (hB _ hrB) (hA _ ha) (hB _ hb)).mp hedge
  · intro col hcol col' hcol' heq
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hcol).1
    obtain ⟨ha',hb'⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hcol').1
    exact Prod.ext
      (dyadicCode_injective_at_depth (hA _ ha) (hA _ ha') (congrArg Prod.fst heq))
      (dyadicCode_injective_at_depth (hB _ hb) (hB _ hb') (congrArg Prod.snd heq))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
theorem DyadicCube.eligiblePaths_subset {d : ℕ} (Q : DyadicCube d)
    (μ : Measure (Space d)) (n : ℕ) (η : Sphere d → ℝ)
    (b : Space d → Sphere d → ℂ) :
    Q.eligiblePaths μ n η b ⊆ Q.occupiedPaths μ n := Finset.filter_subset _ _
theorem DyadicParallelTest.mono {d g C : ℕ} (Q : DyadicCube d)
    {A B : Finset (List (Fin d → Bool))} (hAB : A ⊆ B)
    (p : List (Fin d → Bool)) (w : Space d) (W : ℝ)
    (h : DyadicParallelTest Q B g p w W C) : DyadicParallelTest Q A g p w W C :=
  (Finset.card_le_card (Finset.filter_subset_filter _ hAB)).trans h
theorem DyadicCube.eligiblePaths_witnesses {d n g C : ℕ} (Q : DyadicCube d)
    (μ : Measure (Space d)) (η : Sphere d → ℝ)
    (b : Space d → Sphere d → ℂ) (w₀ : Space d) (δ W : ℝ)
    (hη : ∀ w, 0 ≤ η w)
    (hcap : ∀ w, 0 < η w → ‖(w : Space d)-w₀‖ ≤ δ)
    (hsupport : ∀ p ∈ Q.occupiedPaths μ n,
      ∀ᵐ x ∂μ.restrict (Q.descendant p).carrier,
        ∀ w : Sphere d, b x w ≠ 0 →
          DyadicParallelTest Q (Q.occupiedPaths μ n) g p (w : Space d) W C) :
    DyadicCapWitnesses Q (Q.eligiblePaths μ n η b) g w₀ δ W C := by
  intro p hp
  obtain ⟨hpocc,hpinc⟩ := Finset.mem_filter.mp hp
  obtain ⟨x,w,hx,hw,hbw⟩ := capIncidence_witness
    (μ.restrict (Q.descendant p).carrier) η b hη _ (hsupport p hpocc) hpinc
  exact ⟨w, sphere_norm w, hcap w hw,
    DyadicParallelTest.mono Q (Q.eligiblePaths_subset μ n η b) p w W (hx w hbw)⟩
theorem eligibleDyadicEdge_symm {d : ℕ} (Q₁ Q₂ : DyadicCube d)
    (A B : Finset (List (Fin d → Bool))) (w₁ w₂ : Space d) (τ : ℝ)
    (row col : List (Fin d → Bool) × List (Fin d → Bool)) :
    eligibleDyadicEdge Q₁ Q₂ A B w₁ w₂ τ row col ↔
      eligibleDyadicEdge Q₁ Q₂ A B w₁ w₂ τ col row := by
  simp only [eligibleDyadicEdge, retainedDyadicEdge_symm Q₁ Q₂ w₁ w₂ τ row col]
  tauto
theorem eligibleDyadic_degree {d n g₁ g₂ L C₁ C₂ : ℕ}
    (Q₁ Q₂ : DyadicCube d) (hQ : 0 < Q₁.side) (hside : Q₂.side = Q₁.side)
    (A B : Finset (List (Fin d → Bool)))
    (hA : ∀ p ∈ A, p.length = n) (hB : ∀ p ∈ B, p.length = n)
    (hg₁ : g₁ ≤ n) (hg₂ : g₂ ≤ n)
    (w₁ w₂ : Space d) (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1)
    {τ δ W₁ W₂ : ℝ} (hδ : 0 ≤ δ)
    (hL : 4*τ*((2 : ℝ)^n/Q₁.side) ≤ L)
    (hwidth₁ : 2*τ+2*δ*(Real.sqrt d*(Q₁.side/(2 : ℝ)^g₁)) ≤ W₁)
    (hwidth₂ : 2*τ+2*δ*(Real.sqrt d*(Q₂.side/(2 : ℝ)^g₂)) ≤ W₂)
    (htest₁ : DyadicCapWitnesses Q₁ A g₁ w₁ δ W₁ C₁)
    (htest₂ : DyadicCapWitnesses Q₂ B g₂ w₂ δ W₂ C₂)
    (S : Finset (List (Fin d → Bool) × List (Fin d → Bool)))
    (row : List (Fin d → Bool) × List (Fin d → Bool)) :
    (S.filter (eligibleDyadicEdge Q₁ Q₂ A B w₁ w₂ τ row)).card ≤
      (2*L+1)^d * min (C₁*2^(d*g₁)) (C₂*2^(d*g₂)) := by
  by_cases hr : row ∈ A ×ˢ B
  · have hsub : S.filter (eligibleDyadicEdge Q₁ Q₂ A B w₁ w₂ τ row) ⊆
        (A ×ˢ B).filter (retainedDyadicEdge Q₁ Q₂ w₁ w₂ τ row) := by
      intro col hcol
      obtain ⟨_,hcol,hedge⟩ := (Finset.mem_filter.mp hcol).2
      exact Finset.mem_filter.mpr ⟨hcol,hedge⟩
    apply (Finset.card_le_card hsub).trans
    apply retainedDyadic_degree Q₁ Q₂ hQ hside A B hA hB w₁ w₂ hw₁ hw₂ τ hL row hr
    · exact Q₁.parallel_count hQ A hA hg₁ w₁ (Q₁.descendant row.1).center
        hw₁ hδ hwidth₁ htest₁
    · exact Q₂.parallel_count (hside.symm ▸ hQ) B hB hg₂ w₂ (Q₂.descendant row.2).center
        hw₂ hδ hwidth₂ htest₂
  · have hz : S.filter (eligibleDyadicEdge Q₁ Q₂ A B w₁ w₂ τ row) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro col _ h
      exact hr h.1
    rw [hz, Finset.card_empty]
    exact Nat.zero_le _
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}
theorem parallelGoodSet_local_test (Q : DyadicCube d) (hQ : Q.side = 1)
    (ρ : Measure (Space d)) {a g p : ℕ} (hag : a ≤ g) (hgp : g ≤ p)
    (X P : List (Fin d → Bool)) (hX : X.length = a)
    (w : Sphere d) (W T : ℝ) (hT : 0 ≤ T)
    (hw : w ∈ Regularization.parallelGoodSet Q ρ g p (X++P) W T) :
    DyadicParallelTest (Q.descendant X) ((Q.descendant X).occupiedPaths ρ (p-a))
      (g-a) P w W ⌈T⌉₊ := by
  have hscale : (Q.descendant X).side/(2:ℝ)^(g-a) = 1/(2:ℝ)^g := by
    rw [Q.descendant_side,hX,hQ,div_div,← pow_add,Nat.add_sub_of_le hag]
  let S := ((Q.descendant X).occupiedPaths ρ (p-a)).filter fun z =>
    z.take (g-a) = P.take (g-a) ∧
    ‖((Q.descendant X).descendant z).center-((Q.descendant X).descendant P).center‖ ≤
      Real.sqrt d*((Q.descendant X).side/(2:ℝ)^(g-a)) ∧
    ‖perpendicularPart (w:Space d)
      (((Q.descendant X).descendant z).center-((Q.descendant X).descendant P).center)‖ ≤ W
  have hinj : Function.Injective (fun z : List (Fin d → Bool) => X++z) := by
    intro u v huv
    exact List.append_cancel_left huv
  have hsub : S.image (fun z => X++z) ⊆
      (Regularization.parallelTestCells Q ρ g p (X++P)).filter (fun z =>
        ‖perpendicularPart (w:Space d) ((Q.descendant z).center-(Q.descendant (X++P)).center)‖ ≤ W) := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hu,_,hdist,hperp⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu,hocc⟩ := Finset.mem_filter.mp hu
    have hulen := (mem_cubePaths _ _ _).mp hu
    apply Finset.mem_filter.mpr
    constructor
    · simp only [Regularization.parallelTestCells,Regularization.occupiedCenterCells,
        Finset.mem_filter]
      refine ⟨?_,?_,?_⟩
      · apply (mem_cubePaths _ _ _).mpr
        simp only [List.length_append,hX,hulen]
        omega
      · simpa only [Q.descendant_append] using hocc
      · rw [mem_ball,dist_eq_norm,Q.descendant_append,Q.descendant_append]
        apply hdist.trans_lt
        rw [hscale]
        have hs := sqrt_dimension_le d
        have hr : Real.sqrt d < 10*((d:ℝ)+1) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) d]
        simpa only [div_eq_mul_inv,one_mul] using
          mul_lt_mul_of_pos_right hr (by positivity : 0 < 1/(2:ℝ)^g)
    · simpa only [Q.descendant_append] using hperp
  have hcard : S.card ≤ Regularization.parallelTestCount Q ρ g p (X++P) W w := by
    calc
      S.card = (S.image (fun z => X++z)).card :=
        (Finset.card_image_of_injective S hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hcount : (Regularization.parallelTestCount Q ρ g p (X++P) W w : ℝ) ≤ T := by
    unfold Regularization.parallelGoodSet at hw
    split_ifs at hw with hocc
    · simpa only [ENNReal.toReal_natCast,ENNReal.toReal_ofReal hT] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hw
    · exact False.elim hw
  exact hcard.trans ((Nat.cast_le (α := ℝ)).mp (hcount.trans (Nat.le_ceil T)))
theorem descriptorEndpointGood_graph_test (Q : DyadicCube d) (hQ : Q.side = 1)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    {a g p : ℕ} (hag : a ≤ g) (hgp : g ≤ p)
    (X P : List (Fin d → Bool)) (hX : X.length = a) (hP : P.length = p-a)
    {x : Space d} (hx : x ∈ ((Q.descendant X).descendant P).carrier)
    (w : Sphere d)
    (hw : (x,w) ∈ descriptorEndpointGood Q ρ m N σ J i (.parallel g p)) :
    DyadicParallelTest (Q.descendant X) ((Q.descendant X).occupiedPaths ρ (p-a))
      (g-a) P w (angularTestWidth N σ J i p)
      ⌈((2:ℝ)^N)^(PlanarFalconer.height
        (fun n : ℕ => m n-((d:ℝ)/2)*(n:ℝ)/N) g p+1000*((d:ℝ)+1)*σ)⌉₊ := by
  apply parallelGoodSet_local_test Q hQ ρ hag hgp X P hX w _ _ (by positivity)
  apply (descriptorEndpointGood_on_cell Q ρ m N σ J i (.parallel g p) (X++P) ?_
    (by simpa only [Q.descendant_append] using hx) w).mp hw
  simp only [PlanarFalconer.descriptorAnchor,List.length_append,hX,hP]
  omega
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem height_mono_start (A : ℕ → ℝ) {a g p : ℕ} (hag : a ≤ g) (hgp : g ≤ p) :
    PlanarFalconer.height A g p ≤ PlanarFalconer.height A a p := by
  obtain ⟨j,hgj,hjp,hj⟩ := PlanarFalconer.intervalMin_attained A hgp
  have hmin := PlanarFalconer.intervalMin_le A (hag.trans hgj) hjp
  unfold PlanarFalconer.height
  rw [hj]
  linarith
theorem profile_graph_degree (d : ℕ) (A : ℕ → ℝ) {N : ℕ} (hN : 0 < N)
    {σ : ℝ} (hσ : 0 ≤ σ) {a g p : ℕ} (hag : a ≤ g) (hgp : g ≤ p)
    (hgap : (g:ℝ)-(a:ℝ) ≤ 2*σ*N) :
    (((2*⌈4*((2:ℝ)^N)^(30*σ)⌉₊+1)^d *
      (⌈((2:ℝ)^N)^(PlanarFalconer.height A g p+1000*((d:ℝ)+1)*σ)⌉₊ *
        2^(d*(g-a))) : ℕ) : ℝ) ≤
      2*11^d*((2:ℝ)^N)^(PlanarFalconer.height A a p+
        (1000*((d:ℝ)+1)+32*d)*σ) := by
  let R := (2:ℝ)^N
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hX : 1 ≤ R^(30*σ) := Real.one_le_rpow hR (by positivity)
  have hL : ((2*⌈4*R^(30*σ)⌉₊+1:ℕ):ℝ) ≤ 11*R^(30*σ) := by
    have hh := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*R^(30*σ))).le
    push_cast
    linarith
  have hH := height_mono_start A hag hgp
  have hT : 1 ≤ R^(PlanarFalconer.height A g p+1000*((d:ℝ)+1)*σ) :=
    Real.one_le_rpow hR (add_nonneg (PlanarFalconer.height_nonneg A hgp) (by positivity))
  have hC : (⌈R^(PlanarFalconer.height A g p+1000*((d:ℝ)+1)*σ)⌉₊:ℝ) ≤
      2*R^(PlanarFalconer.height A a p+1000*((d:ℝ)+1)*σ) := by
    calc
      _ ≤ 2*R^(PlanarFalconer.height A g p+1000*((d:ℝ)+1)*σ) := by
        have hh := (Nat.ceil_lt_add_one
          (by positivity : 0 ≤ R^(PlanarFalconer.height A g p+1000*((d:ℝ)+1)*σ))).le
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) (by norm_num)
  have hg : ((2^(d*(g-a)):ℕ):ℝ) ≤ R^(2*(d:ℝ)*σ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    have he : ((d*(g-a):ℕ):ℝ) = (d:ℝ)*((g:ℝ)-a) := by
      rw [Nat.cast_mul,Nat.cast_sub hag]
    rw [← Real.rpow_natCast,he,← dyadic_rpow_change_base hN]
    apply Real.rpow_le_rpow_of_exponent_le hR
    apply (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr
    simpa only [mul_assoc,mul_left_comm,mul_comm] using
      mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg (α := ℝ) d)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_mul]
  apply (mul_le_mul
    (pow_le_pow_left₀ (by positivity) hL d)
    (mul_le_mul hC hg (Nat.cast_nonneg _) (by positivity))
    (by positivity) (by positivity)).trans_eq
  rw [mul_pow]
  have hp : (R^(30*σ))^d = R^(30*(d:ℝ)*σ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hRpos.le]
    congr 1
    ring
  rw [hp]
  calc
    _ = 2*11^d*(R^(30*(d:ℝ)*σ)*
        R^(PlanarFalconer.height A a p+1000*((d:ℝ)+1)*σ)*R^(2*(d:ℝ)*σ)) := by ring
    _ = _ := by rw [← Real.rpow_add hRpos,← Real.rpow_add hRpos]; congr 2; ring
theorem profile_graph_degree_two (d : ℕ) (A₁ A₂ : ℕ → ℝ) {N : ℕ} (hN : 0 < N)
    {σ : ℝ} (hσ : 0 ≤ σ) {a g₁ g₂ p : ℕ}
    (hag₁ : a ≤ g₁) (hgp₁ : g₁ ≤ p) (hgap₁ : (g₁:ℝ)-(a:ℝ) ≤ 2*σ*N)
    (hag₂ : a ≤ g₂) (hgp₂ : g₂ ≤ p) (hgap₂ : (g₂:ℝ)-(a:ℝ) ≤ 2*σ*N) :
    (((2*⌈4*((2:ℝ)^N)^(30*σ)⌉₊+1)^d * min
      (⌈((2:ℝ)^N)^(PlanarFalconer.height A₁ g₁ p+1000*((d:ℝ)+1)*σ)⌉₊ *
        2^(d*(g₁-a)))
      (⌈((2:ℝ)^N)^(PlanarFalconer.height A₂ g₂ p+1000*((d:ℝ)+1)*σ)⌉₊ *
        2^(d*(g₂-a))) : ℕ) : ℝ) ≤
      2*11^d*((2:ℝ)^N)^(min (PlanarFalconer.height A₁ a p)
        (PlanarFalconer.height A₂ a p)+(1000*((d:ℝ)+1)+32*d)*σ) := by
  by_cases h : PlanarFalconer.height A₁ a p ≤ PlanarFalconer.height A₂ a p
  · rw [min_eq_left h]
    exact (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (min_le_left _ _))).trans
      (profile_graph_degree d A₁ hN hσ hag₁ hgp₁ hgap₁)
  · rw [min_eq_right (le_of_not_ge h)]
    exact (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (min_le_right _ _))).trans
      (profile_graph_degree d A₂ hN hσ hag₂ hgp₂ hgap₂)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d : ℕ}
theorem two_profile_graph_prefactor {N : ℕ} (hN : 0 < N)
    (d : ℕ) (m₁ m₂ : ℝ → ℝ) (a p : ℕ) (lam : ℝ) :
    ((profileModelMass m₁ N p/profileModelMass m₁ N a)*
        (profileModelMass m₂ N p/profileModelMass m₂ N a))^2 *
      (2:ℝ)^((d:ℝ)*((p:ℝ)-a)) *
      ((2:ℝ)^N)^((m₁ ((p:ℝ)/N)-m₁ ((a:ℝ)/N))+
        (m₂ ((p:ℝ)/N)-m₂ ((a:ℝ)/N))+4*((d:ℝ)+1)*lam) =
    ((2:ℝ)^N)^(-((m₁ ((p:ℝ)/N)-((d:ℝ)/2)*(p:ℝ)/N)-
      (m₁ ((a:ℝ)/N)-((d:ℝ)/2)*(a:ℝ)/N))-
      ((m₂ ((p:ℝ)/N)-((d:ℝ)/2)*(p:ℝ)/N)-
      (m₂ ((a:ℝ)/N)-((d:ℝ)/2)*(a:ℝ)/N))+4*((d:ℝ)+1)*lam) := by
  have hR : 0 < (2:ℝ)^N := by positivity
  have hr (m : ℝ → ℝ) : profileModelMass m N p/profileModelMass m N a =
      ((2:ℝ)^N)^(-(m ((p:ℝ)/N)-m ((a:ℝ)/N))) := by
    unfold profileModelMass
    rw [← Real.rpow_sub hR]
    congr 1
    ring
  rw [hr m₁,hr m₂,← Real.rpow_add hR,← Real.rpow_natCast,← Real.rpow_mul hR.le,
    ← dyadic_rpow_change_base hN ((d:ℝ)*((p:ℝ)-a)),
    ← Real.rpow_add hR,← Real.rpow_add hR]
  congr 1
  ring
theorem two_profile_graph_contribution_bound (Q₁ Q₂ : DyadicCube d)
    (ρ₁ ρ₂ : Measure (Space d)) {m₁ m₂ : ℝ → ℝ} {N : ℕ} {s₁ s₂ lam : ℝ}
    (hreg₁ : Regularization.RegularizedProfileData Q₁ ρ₁ N s₁ lam m₁)
    (hreg₂ : Regularization.RegularizedProfileData Q₂ ρ₂ N s₂ lam m₂) (hN : 0 < N)
    {a p : ℕ} (hap : a ≤ p) (hp : p ≤ N)
    (X Y : List (Fin d → Bool)) (hX : X.length = a) (hY : Y.length = a)
    (v : ℝ) (Ψ : ℝ → ℝ) (b c : Space d → Sphere d → ℂ)
    (degree : ℕ) {K H E : ℝ} (_hK : 0 ≤ K) (hE : 0 ≤ E)
    (hdegree : (degree:ℝ) ≤ K*((2:ℝ)^N)^H)
    (hchild : ∀ row ∈ (Q₁.descendant X).occupiedPaths ρ₁ (p-a) ×ˢ
        (Q₂.descendant Y).occupiedPaths ρ₂ (p-a),
      independentAngularEnergy p v Ψ
        (fun z => endpointTransform
          (ρ₁.restrict ((Q₁.descendant X).descendant row.1).carrier)
          (profileModelMass m₁ N p) b z.1 z.2)
        (fun z => endpointTransform
          (ρ₂.restrict ((Q₂.descendant Y).descendant row.2).carrier)
          (profileModelMass m₂ N p) c z.1 z.2) ≤ E) :
    twoProfileGraphContribution (Q₁.descendant X) (Q₂.descendant Y)
      ρ₁ ρ₂ m₁ m₂ N a p v Ψ b c degree ≤
      K*((2:ℝ)^N)^(-((m₁ ((p:ℝ)/N)-((d:ℝ)/2)*(p:ℝ)/N)-
        (m₁ ((a:ℝ)/N)-((d:ℝ)/2)*(a:ℝ)/N))-
        ((m₂ ((p:ℝ)/N)-((d:ℝ)/2)*(p:ℝ)/N)-
        (m₂ ((a:ℝ)/N)-((d:ℝ)/2)*(a:ℝ)/N))+H+4*((d:ℝ)+1)*lam)*E := by
  have hs := Finset.sum_le_sum hchild
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  have hrows := hreg₁.pair_count_two hreg₂ hap hp X Y hX hY
  have hsum := hs.trans (mul_le_mul_of_nonneg_right hrows hE)
  have hboth : (degree:ℝ) *
      (∑ row ∈ (Q₁.descendant X).occupiedPaths ρ₁ (p-a) ×ˢ
        (Q₂.descendant Y).occupiedPaths ρ₂ (p-a),
        independentAngularEnergy p v Ψ
          (fun z => endpointTransform
            (ρ₁.restrict ((Q₁.descendant X).descendant row.1).carrier)
            (profileModelMass m₁ N p) b z.1 z.2)
          (fun z => endpointTransform
            (ρ₂.restrict ((Q₂.descendant Y).descendant row.2).carrier)
            (profileModelMass m₂ N p) c z.1 z.2)) ≤
      (K*((2:ℝ)^N)^H) *
        (((2:ℝ)^N)^((m₁ ((p:ℝ)/N)-m₁ ((a:ℝ)/N))+(m₂ ((p:ℝ)/N)-m₂ ((a:ℝ)/N))+4*((d:ℝ)+1)*lam)*E) :=
    (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg degree)).trans
      (mul_le_mul_of_nonneg_right hdegree (by positivity))
  unfold twoProfileGraphContribution
  calc
    _ = (((profileModelMass m₁ N p/profileModelMass m₁ N a)*
        (profileModelMass m₂ N p/profileModelMass m₂ N a))^2 *
        (2:ℝ)^((d:ℝ)*((p:ℝ)-a))) * _ := by ring
    _ ≤ (((profileModelMass m₁ N p/profileModelMass m₁ N a)*
        (profileModelMass m₂ N p/profileModelMass m₂ N a))^2 *
        (2:ℝ)^((d:ℝ)*((p:ℝ)-a))) *
        ((K*((2:ℝ)^N)^H) *
          (((2:ℝ)^N)^((m₁ ((p:ℝ)/N)-m₁ ((a:ℝ)/N))+(m₂ ((p:ℝ)/N)-m₂ ((a:ℝ)/N))+4*((d:ℝ)+1)*lam)*E)) :=
      mul_le_mul_of_nonneg_left hboth (by positivity)
    _ = K * (((profileModelMass m₁ N p/profileModelMass m₁ N a)*
        (profileModelMass m₂ N p/profileModelMass m₂ N a))^2 *
        (2:ℝ)^((d:ℝ)*((p:ℝ)-a)) *
        ((2:ℝ)^N)^((m₁ ((p:ℝ)/N)-m₁ ((a:ℝ)/N))+(m₂ ((p:ℝ)/N)-m₂ ((a:ℝ)/N))+4*((d:ℝ)+1)*lam)) *
        ((2:ℝ)^N)^H * E := by ring
    _ = _ := by
      rw [two_profile_graph_prefactor hN,mul_assoc K,← Real.rpow_add (by positivity)]
      congr 2
      ring_nf
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
theorem retained_dyadic_energy_bound {d n g₁ g₂ L C₁ C₂ : ℕ} {κ : Type}
    (Q₁ Q₂ : DyadicCube d) (hQ : 0 < Q₁.side) (hside : Q₂.side = Q₁.side)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hbB : ∀ x w, ‖b x w‖ ≤ B) (hcC : ∀ x w, ‖c x w‖ ≤ C)
    (K : Finset κ) (η : κ → Sphere d → ℝ) (center : κ → Sphere d)
    (hη : ∀ k ∈ K, ∀ w, 0 ≤ η k w)
    (hpartition : ∀ w, ∑ k ∈ K, η k w = 1)
    {δ τ W₁ W₂ : ℝ} (hδ : 0 ≤ δ)
    (hcap : ∀ k ∈ K, ∀ w, 0 < η k w → ‖(w : Space d)-center k‖ ≤ δ)
    (hg₁ : g₁ ≤ n) (hg₂ : g₂ ≤ n)
    (hL : 4*τ*((2 : ℝ)^n/Q₁.side) ≤ L)
    (hwidth₁ : 2*τ+2*δ*(Real.sqrt d*(Q₁.side/(2 : ℝ)^g₁)) ≤ W₁)
    (hwidth₂ : 2*τ+2*δ*(Real.sqrt d*(Q₂.side/(2 : ℝ)^g₂)) ≤ W₂)
    (hsupport₁ : ∀ p ∈ Q₁.occupiedPaths μ n,
      ∀ᵐ x ∂μ.restrict (Q₁.descendant p).carrier,
        ∀ w : Sphere d, b x w ≠ 0 →
          DyadicParallelTest Q₁ (Q₁.occupiedPaths μ n) g₁ p (w : Space d) W₁ C₁)
    (hsupport₂ : ∀ p ∈ Q₂.occupiedPaths ν n,
      ∀ᵐ x ∂ν.restrict (Q₂.descendant p).carrier,
        ∀ w : Sphere d, c x w ≠ 0 →
          DyadicParallelTest Q₂ (Q₂.occupiedPaths ν n) g₂ p (w : Space d) W₂ C₂)
    (a p v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)] :
    (2 : ℝ)^((d : ℝ)*(v-a)) *
      ‖∫ z, ∑ k ∈ K ×ˢ K, (η k.1 z.2.1 * η k.2 z.2.2) •
        (∑ row ∈ Q₁.occupiedPaths μ n ×ˢ Q₂.occupiedPaths ν n,
          ∑ col ∈ Q₁.occupiedPaths μ n ×ˢ Q₂.occupiedPaths ν n,
          if eligibleDyadicEdge Q₁ Q₂
              (Q₁.eligiblePaths μ n (η k.1) b) (Q₂.eligiblePaths ν n (η k.2) c)
              (center k.1) (center k.2) τ row col then
            dyadicPairTransform Q₁ Q₂ μ ν M₁ M₂ b c row z *
              star (dyadicPairTransform Q₁ Q₂ μ ν M₁ M₂ b c col z) else 0)
        ∂angularProductMeasure d v Ψ‖ ≤
    (2 : ℝ)^((d : ℝ)*(p-a)) *
      ((2*L+1)^d * min (C₁*2^(d*g₁)) (C₂*2^(d*g₂)) : ℕ) *
      ∑ row ∈ Q₁.occupiedPaths μ n ×ˢ Q₂.occupiedPaths ν n,
        independentAngularEnergy p v Ψ
          (fun z => endpointTransform (μ.restrict (Q₁.descendant row.1).carrier) M₁ b z.1 z.2)
          (fun z => endpointTransform (ν.restrict (Q₂.descendant row.2).carrier) M₂ c z.1 z.2) := by
  let S := Q₁.occupiedPaths μ n ×ˢ Q₂.occupiedPaths ν n
  let G := fun k : κ × κ => eligibleDyadicEdge Q₁ Q₂
    (Q₁.eligiblePaths μ n (η k.1) b) (Q₂.eligiblePaths ν n (η k.2) c)
    (center k.1) (center k.2) τ
  let D : ℕ := (2*L+1)^d * min (C₁*2^(d*g₁)) (C₂*2^(d*g₂))
  have hlen₁ : ∀ q ∈ Q₁.occupiedPaths μ n, q.length = n := by
    intro q hq
    exact (mem_cubePaths d n q).mp (Finset.mem_filter.mp hq).1
  have hlen₂ : ∀ q ∈ Q₂.occupiedPaths ν n, q.length = n := by
    intro q hq
    exact (mem_cubePaths d n q).mp (Finset.mem_filter.mp hq).1
  have hdegree (k : κ × κ) (hk : k ∈ K ×ˢ K)
      (row : List (Fin d → Bool) × List (Fin d → Bool)) :
      (S.filter (G k row)).card ≤ D := by
    obtain ⟨hk₁,hk₂⟩ := Finset.mem_product.mp hk
    apply eligibleDyadic_degree Q₁ Q₂ hQ hside _ _
      (fun q hq => hlen₁ q (Q₁.eligiblePaths_subset μ n (η k.1) b hq))
      (fun q hq => hlen₂ q (Q₂.eligiblePaths_subset ν n (η k.2) c hq))
      hg₁ hg₂ _ _ (sphere_norm _) (sphere_norm _) hδ hL hwidth₁ hwidth₂
    · exact Q₁.eligiblePaths_witnesses μ (η k.1) b (center k.1) δ W₁
        (hη k.1 hk₁) (hcap k.1 hk₁) hsupport₁
    · exact Q₂.eligiblePaths_witnesses ν (η k.2) c (center k.2) δ W₂
        (hη k.2 hk₂) (hcap k.2 hk₂) hsupport₂
  have hcolumn (k : κ × κ) (hk : k ∈ K ×ˢ K)
      (col : List (Fin d → Bool) × List (Fin d → Bool)) :
      (S.filter (fun row => G k row col)).card ≤ D := by
    have he : S.filter (fun row => G k row col) = S.filter (G k col) := by
      apply Finset.filter_congr
      intro row _
      exact eligibleDyadicEdge_symm Q₁ Q₂ _ _ _ _ τ row col
    rw [he]
    exact hdegree k hk col
  let U := fun row : List (Fin d → Bool) × List (Fin d → Bool) =>
    fun z : ℝ × Sphere d =>
      endpointTransform (μ.restrict (Q₁.descendant row.1).carrier) M₁ b z.1 z.2
  let V := fun row : List (Fin d → Bool) × List (Fin d → Bool) =>
    fun z : ℝ × Sphere d =>
      endpointTransform (ν.restrict (Q₂.descendant row.2).carrier) M₂ c z.1 z.2
  let bound₁ := fun row : List (Fin d → Bool) × List (Fin d → Bool) =>
    B * (μ.restrict (Q₁.descendant row.1).carrier).real Set.univ / M₁
  let bound₂ := fun row : List (Fin d → Bool) × List (Fin d → Bool) =>
    C * (ν.restrict (Q₂.descendant row.2).carrier).real Set.univ / M₂
  have hs := independentAngularEnergy_graph_schur p v Ψ S (K ×ˢ K) G U V
    (fun _ _ => measurable_endpointTransform _ _ _ hb)
    (fun _ _ => measurable_endpointTransform _ _ _ hc)
    bound₁ bound₂ (fun _ _ => by dsimp [bound₁]; positivity)
    (fun _ _ => by dsimp [bound₂]; positivity)
    (fun _ _ z => endpointTransform_norm_le _ hM₁ b hbB z.1 z.2)
    (fun _ _ z => endpointTransform_norm_le _ hM₂ c hcC z.1 z.2)
    (fun k z => η k.1 z.2.1 * η k.2 z.2.2) D
    (fun z k hk => mul_nonneg (hη k.1 (Finset.mem_product.mp hk).1 z.2.1)
      (hη k.2 (Finset.mem_product.mp hk).2 z.2.2))
    (fun z => by
      rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, hpartition, hpartition, one_mul])
    (fun k hk row _ => by exact_mod_cast hdegree k hk row)
    (fun k hk col _ => by exact_mod_cast hcolumn k hk col)
  have hexp : (2 : ℝ)^((d : ℝ)*(v-a)) =
      (2 : ℝ)^((d : ℝ)*(p-a)) * (2 : ℝ)^((d : ℝ)*(v-p)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [hexp]
  simpa only [mul_assoc, S, G, U, V, D, dyadicPairTransform, angularProductMeasure] using
    mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (by norm_num) _)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
theorem cap_pair_partition {d : ℕ} {κ : Type} (K : Finset κ)
    (η : κ → Sphere d → ℝ) (hpart : ∀ w, ∑ k ∈ K, η k w = 1)
    (w₁ w₂ : Sphere d) : ∑ k ∈ K ×ˢ K, η k.1 w₁*η k.2 w₂ = 1 := by
  rw [Finset.sum_product]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul,hpart,hpart,one_mul]
theorem cap_partition_cross_sum {d : ℕ} {ι κ : Type}
    (S : Finset ι) (K : Finset κ) (η : κ → Sphere d → ℝ)
    (hpart : ∀ w, ∑ k ∈ K, η k w = 1) (F : ι → ℂ) (w₁ w₂ : Sphere d) :
    (∑ i ∈ S, ∑ j ∈ S, F i*star (F j)) =
      ∑ k ∈ K ×ˢ K, ∑ i ∈ S, ∑ j ∈ S,
        (η k.1 w₁*η k.2 w₂) • (F i*star (F j)) := by
  simp_rw [← Finset.smul_sum]
  rw [← Finset.sum_smul,cap_pair_partition K η hpart,one_smul]
theorem integrated_cap_cross_expansion {d : ℕ} {ι κ : Type}
    (S : Finset ι) (K : Finset κ) (η : κ → Sphere d → ℝ)
    (hpart : ∀ w, ∑ k ∈ K, η k w = 1)
    (F : ι → (ℝ × (Sphere d × Sphere d)) → ℂ) (v : ℝ) (Ψ : ℝ → ℝ) :
    (∫ z, ∑ i ∈ S, ∑ j ∈ S, F i z*star (F j z) ∂angularProductMeasure d v Ψ) =
      ∫ z, ∑ k ∈ K ×ˢ K, ∑ i ∈ S, ∑ j ∈ S,
        (η k.1 z.2.1*η k.2 z.2.2) • (F i z*star (F j z))
        ∂angularProductMeasure d v Ψ := by
  apply integral_congr_ae
  filter_upwards with z
  exact cap_partition_cross_sum S K η hpart (fun i => F i z) z.2.1 z.2.2
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem independentAngularEnergy_of_localization
    {d j g₁ g₂ L C₁ C₂ : ℕ} {κ : Type}
    (Q₁ Q₂ : DyadicCube d) (hQ : 0 < Q₁.side) (hside : Q₂.side = Q₁.side)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (Ma₁ Ma₂ Mp₁ Mp₂ : ℝ) (hMa₁ : 0 < Ma₁) (hMa₂ : 0 < Ma₂)
    (hMp₁ : 0 < Mp₁) (hMp₂ : 0 < Mp₂)
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B) (hcB : ∀ x w, ‖c x w‖ ≤ B)
    (K : Finset κ) (η : κ → Sphere d → ℝ) (center : κ → Sphere d)
    (hη : ∀ k ∈ K, ∀ w, 0 ≤ η k w)
    (hpartition : ∀ w, ∑ k ∈ K, η k w = 1)
    {δ τ W₁ W₂ : ℝ} (hδ : 0 ≤ δ)
    (hcap : ∀ k ∈ K, ∀ w, 0 < η k w → ‖(w : Space d)-center k‖ ≤ δ)
    (hg₁ : g₁ ≤ j) (hg₂ : g₂ ≤ j)
    (hL : 4*τ*((2 : ℝ)^j/Q₁.side) ≤ L)
    (hwidth₁ : 2*τ+2*δ*(Real.sqrt d*(Q₁.side/(2 : ℝ)^g₁)) ≤ W₁)
    (hwidth₂ : 2*τ+2*δ*(Real.sqrt d*(Q₂.side/(2 : ℝ)^g₂)) ≤ W₂)
    (hsupport₁ : ∀ q ∈ Q₁.occupiedPaths μ j,
      ∀ᵐ x ∂μ.restrict (Q₁.descendant q).carrier,
        ∀ w : Sphere d, b x w ≠ 0 →
          DyadicParallelTest Q₁ (Q₁.occupiedPaths μ j) g₁ q (w : Space d) W₁ C₁)
    (hsupport₂ : ∀ q ∈ Q₂.occupiedPaths ν j,
      ∀ᵐ x ∂ν.restrict (Q₂.descendant q).carrier,
        ∀ w : Sphere d, c x w ≠ 0 →
          DyadicParallelTest Q₂ (Q₂.occupiedPaths ν j) g₂ q (w : Space d) W₂ C₂)
    (a p v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    {ε : ℝ}
    (herror :
      let S := Q₁.occupiedPaths μ j ×ˢ Q₂.occupiedPaths ν j
      let G := fun k : κ × κ => eligibleDyadicEdge Q₁ Q₂
        (Q₁.eligiblePaths μ j (η k.1) b) (Q₂.eligiblePaths ν j (η k.2) c)
        (center k.1) (center k.2) τ
      let F := fun k : κ × κ => dyadicCapIntegrand Q₁ Q₂ μ ν Mp₁ Mp₂ b c (η k.1) (η k.2)
      ‖(∫ z, ∑ k ∈ K ×ˢ K, ∑ row ∈ S, ∑ col ∈ S, F k row col z ∂angularProductMeasure d v Ψ) -
        (∫ z, ∑ k ∈ K ×ˢ K, ∑ row ∈ S, ∑ col ∈ S,
          if G k row col then F k row col z else 0 ∂angularProductMeasure d v Ψ)‖ ≤ ε) :
    independentAngularEnergy a v Ψ
      (fun z => endpointTransform (μ.restrict Q₁.carrier) Ma₁ b z.1 z.2)
      (fun z => endpointTransform (ν.restrict Q₂.carrier) Ma₂ c z.1 z.2) ≤
    ((Mp₁/Ma₁)*(Mp₂/Ma₂))^2 *
      ((2 : ℝ)^((d : ℝ)*(p-a)) *
        ((2*L+1)^d * min (C₁*2^(d*g₁)) (C₂*2^(d*g₂)) : ℕ) *
        ∑ row ∈ Q₁.occupiedPaths μ j ×ˢ Q₂.occupiedPaths ν j,
          independentAngularEnergy p v Ψ
            (fun z => endpointTransform (μ.restrict (Q₁.descendant row.1).carrier) Mp₁ b z.1 z.2)
            (fun z => endpointTransform (ν.restrict (Q₂.descendant row.2).carrier) Mp₂ c z.1 z.2)) +
      (2 : ℝ)^((d : ℝ)*(v-a))*((Mp₁/Ma₁)*(Mp₂/Ma₂))^2*ε := by
  let S := Q₁.occupiedPaths μ j ×ˢ Q₂.occupiedPaths ν j
  let G := fun k : κ × κ => eligibleDyadicEdge Q₁ Q₂
    (Q₁.eligiblePaths μ j (η k.1) b) (Q₂.eligiblePaths ν j (η k.2) c)
    (center k.1) (center k.2) τ
  let F := fun k : κ × κ => dyadicCapIntegrand Q₁ Q₂ μ ν Mp₁ Mp₂ b c (η k.1) (η k.2)
  let full := ∫ z, ∑ k ∈ K ×ˢ K, ∑ row ∈ S, ∑ col ∈ S, F k row col z
    ∂angularProductMeasure d v Ψ
  let kept := ∫ z, ∑ k ∈ K ×ˢ K, ∑ row ∈ S, ∑ col ∈ S,
    if G k row col then F k row col z else 0 ∂angularProductMeasure d v Ψ
  have hfull : independentAngularEnergy a v Ψ
      (fun z => endpointTransform (μ.restrict Q₁.carrier) Ma₁ b z.1 z.2)
      (fun z => endpointTransform (ν.restrict Q₂.carrier) Ma₂ c z.1 z.2) =
      (2 : ℝ)^((d : ℝ)*(v-a))*((Mp₁/Ma₁)*(Mp₂/Ma₂))^2*‖full‖ := by
    rw [independentAngularEnergy_dyadic_expansion Q₁ Q₂ μ ν j a v Ψ
      Ma₁ Ma₂ Mp₁ Mp₂ hMa₁ hMa₂ hMp₁.ne' hMp₂.ne' b c hb hc hB hB hbB hcB]
    rw [integrated_cap_cross_expansion S K η hpartition]
    rfl
  have hkept : kept = ∫ z, ∑ k ∈ K ×ˢ K, (η k.1 z.2.1*η k.2 z.2.2) •
      (∑ row ∈ S, ∑ col ∈ S, if G k row col then
        dyadicPairTransform Q₁ Q₂ μ ν Mp₁ Mp₂ b c row z *
        star (dyadicPairTransform Q₁ Q₂ μ ν Mp₁ Mp₂ b c col z) else 0)
      ∂angularProductMeasure d v Ψ := by
    apply integral_congr_ae
    filter_upwards with z
    simp only [F,dyadicCapIntegrand,Finset.smul_sum,smul_ite,smul_zero]
  have hret := retained_dyadic_energy_bound Q₁ Q₂ hQ hside μ ν Mp₁ Mp₂ hMp₁ hMp₂
    b c hb hc hB hB hbB hcB K η center hη hpartition hδ hcap hg₁ hg₂ hL
    hwidth₁ hwidth₂ hsupport₁ hsupport₂ a p v Ψ
  change (2 : ℝ)^((d : ℝ)*(v-a))*‖_‖ ≤ _ at hret
  rw [← hkept] at hret
  have he : ‖full-kept‖ ≤ ε := herror
  have hnorm : ‖full‖ ≤ ‖kept‖+ε := by
    calc
      _ = ‖kept+(full-kept)‖ := by congr 1; abel
      _ ≤ ‖kept‖+‖full-kept‖ := norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl he
  rw [hfull]
  calc
    _ ≤ (2 : ℝ)^((d : ℝ)*(v-a))*((Mp₁/Ma₁)*(Mp₂/Ma₂))^2*(‖kept‖+ε) := by gcongr
    _ = ((Mp₁/Ma₁)*(Mp₂/Ma₂))^2*((2 : ℝ)^((d : ℝ)*(v-a))*‖kept‖) +
        (2 : ℝ)^((d : ℝ)*(v-a))*((Mp₁/Ma₁)*(Mp₂/Ma₂))^2*ε := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hret (sq_nonneg _)) le_rfl
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
theorem capPairAmplitude_supported_derivatives {n : ℕ}
    (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (η : Sphere (n+2) → ℝ)
    (b b' : Space (n+2) → Sphere (n+2) → ℂ)
    (x : Space (n+2) × Space (n+2)) (m : ℕ)
    {δ H B B' D : ℝ} (hδ : 0 < δ) (hsmall : δ ≤ 1/2)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (hB' : 0 ≤ B') (hD : 0 ≤ D) (hscale : δ⁻¹ ≤ D)
    (hcap : ∀ z, η z ≠ 0 → ‖(z : Space (n+2))-e (chartPole n)‖ ≤ δ)
    (hη : ∀ y : Space n, ContDiff ℝ ∞ (rotatedChartAmplitude e (fun w => (η w : ℂ)) y))
    (hb : ∀ y : Space n, ContDiff ℝ ∞ (rotatedChartAmplitude e (b x.1) y))
    (hb' : ∀ y : Space n, ContDiff ℝ ∞ (rotatedChartAmplitude e (b' x.2) y))
    (hηb : ∀ k ≤ m, ∀ y : Space n, ‖y‖ ≤ 1 → ∀ u ∈ Icc (-1 : ℝ) 1,
      ‖iteratedDeriv k (rotatedChartAmplitude e (fun w => (η w : ℂ)) y) u‖ ≤ H*(δ⁻¹)^k)
    (hbb : ∀ k ≤ m, ∀ y : Space n, ‖y‖ ≤ 1 → ∀ u ∈ Icc (-1 : ℝ) 1,
      ‖iteratedDeriv k (rotatedChartAmplitude e (b x.1) y) u‖ ≤ B*D^k)
    (hb'b : ∀ k ≤ m, ∀ y : Space n, ‖y‖ ≤ 1 → ∀ u ∈ Icc (-1 : ℝ) 1,
      ‖iteratedDeriv k (rotatedChartAmplitude e (b' x.2) y) u‖ ≤ B'*D^k) :
    ∀ k ≤ m, ∀ y : Space n, ‖y‖ ≤ 1 →
      ∀ u ∈ tsupport (rotatedChartAmplitude e (capPairAmplitude η b b' x) y),
      ‖iteratedDeriv k (rotatedChartAmplitude e (capPairAmplitude η b b' x) y) u‖ ≤
        (4^m*H*B*B')*D^k := by
  have hpcap := capPairAmplitude_cap_support η b b' (e (chartPole n)) δ hcap x
  have hs := (cap_amplitude_chart_support e (capPairAmplitude η b b' x) hδ.le hsmall hpcap).2.2
  intro k hk y hy u hu
  have hui := hs y hu
  apply capPairAmplitude_chart_derivatives e η b b' x y m (hη y) (hb y) (hb' y)
    hH hB hB' hD u (fun j hj => ?_) (fun j hj => hbb j hj y hy u hui)
    (fun j hj => hb'b j hj y hy u hui) k hk
  exact (hηb j hj y hy u hui).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) hscale j) hH)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem shell_ae_radius_lower (v : ℝ) (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4) :
    ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ, (2 : ℝ)^v/4 < r := by
  filter_upwards [PlanarFalconer.sourceAngularShellMeasure_ae_nonzero v Ψ hΨ] with r hr
  have hh := (hs _ hr).1
  have hp : 0 < (2 : ℝ)^v := Real.rpow_pos_of_pos (by norm_num) _
  have h := (lt_div_iff₀ hp).mp hh
  linarith
theorem shell_nonstationary_integral_bound (v : ℝ) (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W)
    (F : ℝ → ℂ) (m : ℕ) {C D τ : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hτ : 0 < τ)
    (hF : ∀ r, (2 : ℝ)^v/4 < r → ‖F r‖ ≤ C*(D/(r*τ))^m) :
    ‖∫ r, F r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ‖ ≤
      (C*(4*D/((2 : ℝ)^v*τ))^m)*(4*W) := by
  have hu : ∀ t, 4 < t → Ψ t = 0 := by
    intro t ht
    by_contra hn
    exact (not_lt_of_ge (hs t hn).2.le) ht
  let := PlanarFalconer.sourceAngularShellMeasure_finite v Ψ hW hw hu
  have hp : 0 < (2 : ℝ)^v := Real.rpow_pos_of_pos (by norm_num) _
  have hbound : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      ‖F r‖ ≤ C*(4*D/((2 : ℝ)^v*τ))^m := by
    filter_upwards [shell_ae_radius_lower v Ψ hΨ hs] with r hr
    have hr0 : 0 < r := lt_trans (by positivity) hr
    apply (hF r hr).trans
    apply mul_le_mul_of_nonneg_left _ hC
    apply pow_le_pow_left₀ (by positivity)
    apply (div_le_div_of_nonneg_left hD
      (mul_pos (div_pos hp (by norm_num)) hτ)
      (mul_le_mul_of_nonneg_right hr.le hτ.le)).trans_eq
    field_simp
  apply (norm_integral_le_of_norm_le_const hbound).trans
  apply mul_le_mul_of_nonneg_left
    (PlanarFalconer.sourceAngularShellMeasure_real_mass_le v Ψ hW hw hu)
    (by positivity)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem discarded_cap_term_bound {X : Type} [MeasurableSpace X]
    (hpublished : PublishedGnomonicSurface) (n m : ℕ) (hn : 1 ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (w d : Space (n+2)) (τ δ : ℝ),
      ‖w‖ = 1 → 0 < τ → 0 ≤ δ → δ ≤ 1/2 → τ < ‖perpendicularPart w d‖ →
      ∃ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), e (chartPole n) = w ∧
        ∀ (μ : Measure X) [IsFiniteMeasure μ] (v₁ v₂ : X → Space (n+2)),
          Measurable v₁ → Measurable v₂ →
          ∀ (b₁ b₂ : X → Sphere (n+2) → ℂ),
          Measurable (Function.uncurry b₁) → Measurable (Function.uncurry b₂) →
          (∀ x z, b₁ x z ≠ 0 → ‖(z : Space (n+2))-w‖ ≤ δ) →
          (∀ x y, ‖y‖ ≤ 1 → ContDiff ℝ ∞ (rotatedChartAmplitude e (b₁ x) y)) →
          ∀ (B₁ B₂ C D v : ℝ) (Ψ : ℝ → ℝ),
          0 ≤ B₁ → 0 ≤ B₂ → 0 ≤ C → 1 ≤ D →
          (∀ x z, ‖b₁ x z‖ ≤ B₁) → (∀ x z, ‖b₂ x z‖ ≤ B₂) →
          (∀ x, (∃ z, b₁ x z ≠ 0) → ‖v₁ x‖ ≤ (τ/4)*D) →
          (∀ x, (∃ z, b₁ x z ≠ 0) → ‖v₁ x-d‖+8*δ*‖d‖ ≤ τ/2) →
          (∀ k ≤ m, ∀ x y, ‖y‖ ≤ 1 → ∀ u ∈ tsupport (rotatedChartAmplitude e (b₁ x) y),
            ‖iteratedDeriv k (rotatedChartAmplitude e (b₁ x) y) u‖ ≤ C*D^k) →
          Measurable Ψ → (∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4) →
          ∀ W : ℝ, 0 ≤ W → (∀ t, Ψ t ≤ W) →
          ‖∫ r, ∫ z : Sphere (n+2) × Sphere (n+2), ∫ x,
            Complex.exp (Complex.I*(r : ℂ)*
              ((inner ℝ (z.1 : Space (n+2)) (v₁ x) : ℂ)+
               (inner ℝ (z.2 : Space (n+2)) (v₂ x) : ℂ))) * b₁ x z.1 * b₂ x z.2
            ∂μ ∂(sphereMeasure (n+2)).prod (sphereMeasure (n+2))
            ∂PlanarFalconer.sourceAngularShellMeasure v Ψ‖ ≤
          (A*C*B₂*(sphereMeasure (n+2)).real univ*μ.real univ) *
            (16*D/((2 : ℝ)^v*τ))^m*(4*W) := by
  obtain ⟨A,hA,he⟩ := failed_cap_sphere_nonstationary hpublished n m hn
  refine ⟨A,hA,?_⟩
  intro w d τ δ hw hτ hδ hsmall hbad
  obtain ⟨e,hew,hest⟩ := he w d τ δ hw hτ hδ hsmall hbad
  refine ⟨e,hew,?_⟩
  intro μ hμ v₁ v₂ hv₁ hv₂ b₁ b₂ hb₁ hb₂ hcap hsmooth B₁ B₂ C D v Ψ
    hB₁ hB₂ hC hD hbound₁ hbound₂ hv herr hder hΨ hs W hW hΨW
  let F : ℝ → ℂ := fun r => ∫ z : Sphere (n+2) × Sphere (n+2), ∫ x,
    Complex.exp (Complex.I*(r : ℂ)*
      ((inner ℝ (z.1 : Space (n+2)) (v₁ x) : ℂ)+
       (inner ℝ (z.2 : Space (n+2)) (v₂ x) : ℂ))) * b₁ x z.1 * b₂ x z.2
    ∂μ ∂(sphereMeasure (n+2)).prod (sphereMeasure (n+2))
  have hfirst (r : ℝ) (hr : 0 < r) (x : X) :
      ‖∫ z, sphereOscillator r (v₁ x) z*b₁ x z ∂sphereMeasure (n+2)‖ ≤
        A*C*(D/(r*(τ/4)))^m := by
    by_cases hactive : ∃ z, b₁ x z ≠ 0
    · exact hest (v₁ x) (b₁ x) (hb₁.comp (measurable_const.prodMk measurable_id))
        (hcap x) (hsmooth x) B₁ C D r hC hD hr (hbound₁ x) (hv x hactive) (herr x hactive)
        (fun k hk y hy u hu => hder k hk x y hy u hu)
    · have hz : ∀ z, b₁ x z = 0 := by simpa only [not_exists,not_not] using hactive
      simp only [hz,mul_zero,integral_zero,norm_zero]
      positivity
  have hF (r : ℝ) (hr : (2 : ℝ)^v/4 < r) : ‖F r‖ ≤
      (A*C*B₂*(sphereMeasure (n+2)).real univ*μ.real univ)*(D/(r*(τ/4)))^m := by
    have hr0 : 0 < r := lt_trans (by positivity) hr
    have hswap := angular_pair_spatial_swap μ r v₁ v₂ hv₁ hv₂ b₁ b₂ hb₁ hb₂
      hB₁ hB₂ hbound₁ hbound₂
    have heq : F r = ∫ x, ∫ z : Sphere (n+2) × Sphere (n+2),
        Complex.exp (Complex.I*(r : ℂ)*
          ((inner ℝ (z.1 : Space (n+2)) (v₁ x) : ℂ)+
           (inner ℝ (z.2 : Space (n+2)) (v₂ x) : ℂ))) * b₁ x z.1 * b₂ x z.2
        ∂(sphereMeasure (n+2)).prod (sphereMeasure (n+2)) ∂μ := by
      rw [show F r = _ from hswap]
      apply integral_congr_ae
      filter_upwards with x
      exact (angular_pair_factorization r (v₁ x) (v₂ x) (b₁ x) (b₂ x)).symm
    rw [heq]
    apply (angular_pair_outer_bound μ r v₁ v₂ b₁ b₂ (by positivity)
      (hfirst r hr0) hbound₂).trans_eq
    ring
  have hh := shell_nonstationary_integral_bound v Ψ hΨ hs hW hΨW F m
    (show 0 ≤ A*C*B₂*(sphereMeasure (n+2)).real univ*μ.real univ by positivity)
    (zero_le_one.trans hD) (show 0 < τ/4 by positivity) hF
  convert hh using 1
  congr 2
  congr 1
  field_simp
  ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem perpendicular_endpoint_cross_term
    (hpublished : PublishedGnomonicSurface) (n m : ℕ) (hn : 1 ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (w d₀ : Space (n+2)) (τ δ : ℝ),
      ‖w‖ = 1 → 0 < τ → 0 < δ → δ ≤ 1/2 → τ < ‖perpendicularPart w d₀‖ →
      ∀ (μ μ' ν ν' : Measure (Space (n+2)))
        [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure ν] [IsFiniteMeasure ν'],
      ∀ (η θ : Sphere (n+2) → ℝ), Measurable η → Measurable θ →
      (∀ z, |η z| ≤ 1) → (∀ z, |θ z| ≤ 1) →
      (∀ z, η z ≠ 0 → ‖(z : Space (n+2))-w‖ ≤ δ) →
      ∀ (b b' c c' : Space (n+2) → Sphere (n+2) → ℂ),
      Measurable (Function.uncurry b) → Measurable (Function.uncurry b') →
      Measurable (Function.uncurry c) → Measurable (Function.uncurry c') →
      (∀ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), ∀ y : Space n,
        ContDiff ℝ ∞ (rotatedChartAmplitude e (fun z => (η z : ℂ)) y)) →
      (∀ x, ∀ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), ∀ y : Space n,
        ContDiff ℝ ∞ (rotatedChartAmplitude e (b x) y)) →
      (∀ x, ∀ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), ∀ y : Space n,
        ContDiff ℝ ∞ (rotatedChartAmplitude e (b' x) y)) →
      ∀ (H B D : ℝ), 0 ≤ H → 0 ≤ B → 1 ≤ D → δ⁻¹ ≤ D →
      (∀ x z, ‖b x z‖ ≤ B) → (∀ x z, ‖b' x z‖ ≤ B) →
      (∀ x z, ‖c x z‖ ≤ B) → (∀ x z, ‖c' x z‖ ≤ B) →
      (∀ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), ∀ k ≤ m,
        ∀ y : Space n, ‖y‖ ≤ 1 → ∀ u ∈ Icc (-1 : ℝ) 1,
        ‖iteratedDeriv k (rotatedChartAmplitude e (fun z => (η z : ℂ)) y) u‖ ≤ H*(δ⁻¹)^k) →
      (∀ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), ∀ k ≤ m,
        ∀ x, ∀ y : Space n, ‖y‖ ≤ 1 → ∀ u ∈ Icc (-1 : ℝ) 1,
        ‖iteratedDeriv k (rotatedChartAmplitude e (b x) y) u‖ ≤ B*D^k) →
      (∀ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), ∀ k ≤ m,
        ∀ x, ∀ y : Space n, ‖y‖ ≤ 1 → ∀ u ∈ Icc (-1 : ℝ) 1,
        ‖iteratedDeriv k (rotatedChartAmplitude e (b' x) y) u‖ ≤ B*D^k) →
      (∀ x : Space (n+2) × Space (n+2), (∃ z, capPairAmplitude η b b' x z ≠ 0) →
        ‖x.1-x.2‖ ≤ (τ/4)*D) →
      (∀ x : Space (n+2) × Space (n+2), (∃ z, capPairAmplitude η b b' x z ≠ 0) →
        ‖(x.1-x.2)-d₀‖+8*δ*‖d₀‖ ≤ τ/2) →
      ∀ (M M' P P' v : ℝ) (Ψ : ℝ → ℝ), Measurable Ψ →
      (∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4) → ∀ W : ℝ, 0 ≤ W → (∀ t, Ψ t ≤ W) →
      ‖endpointCapCrossTerm μ μ' ν ν' M M' P P' v Ψ b b' c c' η θ‖ ≤
        |(M⁻¹*M'⁻¹)*(P⁻¹*P'⁻¹)| *
          (A*(4^m*H*B*B)*(B*B)*(sphereMeasure (n+2)).real univ*
            ((μ.prod μ').prod (ν.prod ν')).real univ) *
          (16*D/((2 : ℝ)^v*τ))^m*(4*W) := by
  let X := (Space (n+2) × Space (n+2)) × (Space (n+2) × Space (n+2))
  obtain ⟨A,hA,hmain⟩ := discarded_cap_term_bound (X := X) hpublished n m hn
  refine ⟨A,hA,?_⟩
  intro w d₀ τ δ hw hτ hδ hsmall hbad
  obtain ⟨e,hew,he⟩ := hmain w d₀ τ δ hw hτ hδ.le hsmall hbad
  intro μ μ' ν ν' _ _ _ _ η θ hη hθ hηnorm hθnorm hcap
    b b' c c' hb hb' hc hc' hηsmooth hbsmooth hb'smooth
    H B D hH hB hD hscale hbB hb'B hcB hc'B hηder hbder hb'der hv herr
    M M' P P' v Ψ hΨ hs W hW hΨW
  let μ₄ := (μ.prod μ').prod (ν.prod ν')
  let a₁ : X → Sphere (n+2) → ℂ := fun x z => capPairAmplitude η b b' x.1 z
  let a₂ : X → Sphere (n+2) → ℂ := fun x z => capPairAmplitude θ c c' x.2 z
  have ha₁ : Measurable (Function.uncurry a₁) :=
    (capPairAmplitude_measurable η hη b b' hb hb').comp
      (measurable_fst.fst.prodMk measurable_snd)
  have ha₂ : Measurable (Function.uncurry a₂) :=
    (capPairAmplitude_measurable θ hθ c c' hc hc').comp
      (measurable_fst.snd.prodMk measurable_snd)
  have hcap₁ (x : X) (z : Sphere (n+2)) (hz : a₁ x z ≠ 0) :
      ‖(z : Space (n+2))-w‖ ≤ δ := capPairAmplitude_cap_support η b b' w δ hcap x.1 z hz
  have hb₁ (x : X) (z : Sphere (n+2)) : ‖a₁ x z‖ ≤ B*B := by
    simpa only [one_mul] using capPairAmplitude_norm_le η b b' zero_le_one hB hηnorm hbB hb'B x.1 z
  have hb₂ (x : X) (z : Sphere (n+2)) : ‖a₂ x z‖ ≤ B*B := by
    simpa only [one_mul] using capPairAmplitude_norm_le θ c c' zero_le_one hB hθnorm hcB hc'B x.2 z
  have hpairSmooth (x : X) (y : Space n) (_hy : ‖y‖ ≤ 1) :
      ContDiff ℝ ∞ (rotatedChartAmplitude e (a₁ x) y) :=
    capPairAmplitude_chart_smooth e η b b' x.1 y (hηsmooth e y)
      (hbsmooth x.1.1 e y) (hb'smooth x.1.2 e y)
  have hpairDer (k : ℕ) (hk : k ≤ m) (x : X) (y : Space n) (hy : ‖y‖ ≤ 1)
      (u : ℝ) (hu : u ∈ tsupport (rotatedChartAmplitude e (a₁ x) y)) :
      ‖iteratedDeriv k (rotatedChartAmplitude e (a₁ x) y) u‖ ≤ (4^m*H*B*B)*D^k := by
    apply capPairAmplitude_supported_derivatives e η b b' x.1 m hδ hsmall
      hH hB hB (zero_le_one.trans hD) hscale
      (fun z hz => by simpa only [hew] using hcap z hz)
      (hηsmooth e) (hbsmooth x.1.1 e) (hb'smooth x.1.2 e)
      (hηder e) (fun j hj => hbder e j hj x.1.1)
      (fun j hj => hb'der e j hj x.1.2) k hk y hy u hu
  have hh := he μ₄ (fun x => x.1.1-x.1.2) (fun x => x.2.1-x.2.2)
    (by fun_prop) (by fun_prop) a₁ a₂ ha₁ ha₂ hcap₁ hpairSmooth
    (B*B) (B*B) (4^m*H*B*B) D v Ψ (by positivity) (by positivity) (by positivity) hD
    hb₁ hb₂ (fun x hx => hv x.1 hx) (fun x hx => herr x.1 hx) hpairDer hΨ hs W hW hΨW
  rw [endpointCapCrossTerm_four_point,norm_smul,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_eq
  ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem dyadic_perpendicular_cross_term
    (hpublished : PublishedGnomonicSurface) (n m : ℕ) (hn : 1 ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (Q₁ Q₂ : DyadicCube (n+2)), 0 < Q₁.side →
      ∀ (μ ν : Measure (Space (n+2))) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      ∀ (j : ℕ) (row col : List (Fin (n+2) → Bool) × List (Fin (n+2) → Bool)),
      row.1.length = j → col.1.length = j →
      ∀ (w : Sphere (n+2)) (τ δ H B D : ℝ), 0 < τ → 0 < δ → δ ≤ 1/2 →
      0 ≤ H → 0 ≤ B → 1 ≤ D → δ⁻¹ ≤ D →
      Real.sqrt (n+2 : ℕ)*Q₁.side ≤ (τ/4)*D →
      2*Real.sqrt (n+2 : ℕ)*(Q₁.side/(2 : ℝ)^j)+8*δ*(Real.sqrt (n+2 : ℕ)*Q₁.side) ≤ τ/2 →
      τ < ‖perpendicularPart (w : Space (n+2))
        ((Q₁.descendant row.1).center-(Q₁.descendant col.1).center)‖ →
      ∀ (η θ : Sphere (n+2) → ℝ), ChartCapControl m η (w : Space (n+2)) δ H →
      Measurable θ → (∀ z, |θ z| ≤ 1) →
      ∀ (b c : Space (n+2) → Sphere (n+2) → ℂ),
      ChartSymbolControl m b B D → Measurable (Function.uncurry c) → (∀ x z, ‖c x z‖ ≤ B) →
      ∀ (M₁ M₂ v : ℝ) (Ψ : ℝ → ℝ), 0 < M₁ → 0 < M₂ →
      Measurable Ψ → (∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4) →
      ∀ W : ℝ, 0 ≤ W → (∀ t, Ψ t ≤ W) →
      ‖endpointCapCrossTerm (μ.restrict (Q₁.descendant row.1).carrier)
        (μ.restrict (Q₁.descendant col.1).carrier) (ν.restrict (Q₂.descendant row.2).carrier)
        (ν.restrict (Q₂.descendant col.2).carrier) M₁ M₁ M₂ M₂ v Ψ b b c c η θ‖ ≤
      |(M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹)| *
        (A*(4^m*H*B*B)*(B*B)*(sphereMeasure (n+2)).real univ*
          (((μ.restrict (Q₁.descendant row.1).carrier).prod
            (μ.restrict (Q₁.descendant col.1).carrier)).prod
            ((ν.restrict (Q₂.descendant row.2).carrier).prod
              (ν.restrict (Q₂.descendant col.2).carrier))).real univ) *
        (16*D/((2 : ℝ)^v*τ))^m*(4*W) := by
  obtain ⟨A,hA,hmain⟩ := perpendicular_endpoint_cross_term hpublished n m hn
  refine ⟨A,hA,?_⟩
  intro Q₁ Q₂ hQ μ ν _ _ j row col hrow hcol w τ δ H B D hτ hδ hδsmall
    hH hB hD hδD hnorm herr hbad η θ hη hθ hθbound b c hb hc hcB
    M₁ M₂ v Ψ _hM₁ _hM₂ hΨ hΨsupp W hW hΨW
  have hbrow := hb.cell hB (zero_le_one.trans hD) (Q₁.descendant row.1)
  have hbcol := hb.cell hB (zero_le_one.trans hD) (Q₁.descendant col.1)
  have hcRow := cellSymbol_measurable (Q₂.descendant row.2) c hc
  have hcCol := cellSymbol_measurable (Q₂.descendant col.2) c hc
  rw [endpointCapCrossTerm_cellSymbols]
  apply hmain w ((Q₁.descendant row.1).center-(Q₁.descendant col.1).center)
    τ δ (sphere_norm w) hτ hδ hδsmall hbad
    _ _ _ _ η θ hη.measurable hθ hη.bound hθbound hη.support
    _ _ _ _ hbrow.measurable hbcol.measurable hcRow hcCol
    hη.smooth hbrow.smooth hbcol.smooth H B D hH hB hD hδD
    hbrow.bound hbcol.bound
    (cellSymbol_bound _ c hB hcB) (cellSymbol_bound _ c hB hcB)
    hη.derivative hbrow.derivative hbcol.derivative
  · intro x hx
    exact ((cellCapPair_displacement_bounds Q₁ hQ row.1 col.1 hrow hcol η b b
      x hδ.le hx).1).trans hnorm
  · intro x hx
    exact ((cellCapPair_displacement_bounds Q₁ hQ row.1 col.1 hrow hcol η b b
      x hδ.le hx).2).trans herr
  · exact hΨ
  · exact hΨsupp
  · exact hW
  · exact hΨW
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
theorem longitudinal_discarded_cap_term_bound {d : ℕ} {X : Type} [MeasurableSpace X]
    (φ : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ t, Ψ t ≤ W) (hz : ∀ t, 4 < t → Ψ t = 0)
    {α : ℝ} (hα : 0 < α) (T : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (μ : Measure X) [IsFiniteMeasure μ], ∀ R : ℝ, 1 ≤ R → ∀ v τ δ : ℝ,
      0 ≤ δ → 4*Real.pi*R^α ≤ (2 : ℝ)^v*τ →
      ∀ (w₁ w₂ d₁ d₂ : Space d),
      τ < |inner ℝ w₁ d₁+inner ℝ w₂ d₂| →
      ∀ (v₁ v₂ : X → Space d), Measurable v₁ → Measurable v₂ →
      ∀ (b₁ b₂ : X → Sphere d → ℂ),
      Measurable (Function.uncurry b₁) → Measurable (Function.uncurry b₂) →
      (∀ x z, b₁ x z ≠ 0 → ‖(z : Space d)-w₁‖ ≤ δ) →
      (∀ x z, b₂ x z ≠ 0 → ‖(z : Space d)-w₂‖ ≤ δ) →
      (∀ x, (∃ z, b₁ x z ≠ 0) → (∃ z, b₂ x z ≠ 0) →
        (‖v₁ x-d₁‖+δ*‖d₁‖)+(‖v₂ x-d₂‖+δ*‖d₂‖) ≤ τ/2) →
      ∀ B₁ B₂ : ℝ, 0 ≤ B₁ → 0 ≤ B₂ →
      (∀ x z, ‖b₁ x z‖ ≤ B₁) → (∀ x z, ‖b₂ x z‖ ≤ B₂) →
      ‖expandedCapTerm μ v Ψ v₁ v₂ b₁ b₂‖ ≤
        B₁*B₂*A*((sphereMeasure d).real univ)^2*μ.real univ*R^(-T) := by
  obtain ⟨A,hA,hdecay⟩ := radial_discarded_term_bound_uniform
    (X := (Sphere d × Sphere d) × X) φ Ψ hφ hΨ hpos hzero hα T
  refine ⟨A,hA,?_⟩
  intro μ hμ R hR v τ δ _hδ hfreq w₁ w₂ d₁ d₂ hbad v₁ v₂ hv₁ hv₂
    b₁ b₂ hb₁ hb₂ hcap₁ hcap₂ herr B₁ B₂ hB₁ hB₂ hbound₁ hbound₂
  rw [expandedCapTerm_radial_swap μ v Ψ hW hΨW hz v₁ v₂ hv₁ hv₂ b₁ b₂ hb₁ hb₂
    hB₁ hbound₁ hbound₂]
  let σ := ((sphereMeasure d).prod (sphereMeasure d)).prod μ
  have hh := hdecay σ R hR v
    (fun p : (Sphere d × Sphere d) × X => b₁ p.2 p.1.1*b₂ p.2 p.1.2)
    (fun p => inner ℝ (p.1.1 : Space d) (v₁ p.2)+inner ℝ (p.1.2 : Space d) (v₂ p.2))
    (B₁*B₂) (mul_nonneg hB₁ hB₂) (fun p => by
      rw [norm_mul]
      exact mul_le_mul (hbound₁ _ _) (hbound₂ _ _) (norm_nonneg _) hB₁) (by
      intro p hp
      obtain ⟨hp₁,hp₂⟩ := mul_ne_zero_iff.mp hp
      have he₁ := hcap₁ p.2 p.1.1 hp₁
      have he₂ := hcap₂ p.2 p.1.2 hp₂
      have he : (‖v₁ p.2-d₁‖+‖(p.1.1 : Space d)-w₁‖*‖d₁‖)+
          (‖v₂ p.2-d₂‖+‖(p.1.2 : Space d)-w₂‖*‖d₂‖) ≤ τ/2 := by
        apply le_trans _ (herr p.2 ⟨p.1.1,hp₁⟩ ⟨p.1.2,hp₂⟩)
        gcongr
      have hl := longitudinal_failure_nonstationary
        (sphere_norm p.1.1) (sphere_norm p.1.2) (v₁ p.2) (v₂ p.2) d₁ d₂ hbad he
      have ht : (2 : ℝ)^v*τ/2 ≤ (2 : ℝ)^v*
          |inner ℝ (p.1.1 : Space d) (v₁ p.2)+inner ℝ (p.1.2 : Space d) (v₂ p.2)| := by
        nlinarith [mul_le_mul_of_nonneg_left hl
          (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) v))]
      linarith)
  apply hh.trans_eq
  dsimp only [σ]
  rw [show (univ : Set ((Sphere d × Sphere d) × X)) = univ ×ˢ univ by simp,
    measureReal_prod_prod]
  rw [show (univ : Set (Sphere d × Sphere d)) = univ ×ˢ univ by simp,
    measureReal_prod_prod]
  ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
theorem longitudinal_endpoint_cross_term {d : ℕ}
    (φ : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ t, Ψ t ≤ W) (hz : ∀ t, 4 < t → Ψ t = 0)
    {α : ℝ} (hα : 0 < α) (T : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (μ μ' ν ν' : Measure (Space d))
        [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure ν] [IsFiniteMeasure ν'],
      ∀ R : ℝ, 1 ≤ R → ∀ v τ δ : ℝ, 0 ≤ δ → 4*Real.pi*R^α ≤ (2 : ℝ)^v*τ →
      ∀ (w₁ w₂ d₁ d₂ : Space d), τ < |inner ℝ w₁ d₁+inner ℝ w₂ d₂| →
      ∀ (η θ : Sphere d → ℝ), Measurable η → Measurable θ →
      (∀ z, |η z| ≤ 1) → (∀ z, |θ z| ≤ 1) →
      (∀ z, η z ≠ 0 → ‖(z : Space d)-w₁‖ ≤ δ) →
      (∀ z, θ z ≠ 0 → ‖(z : Space d)-w₂‖ ≤ δ) →
      ∀ (b b' c c' : Space d → Sphere d → ℂ),
      Measurable (Function.uncurry b) → Measurable (Function.uncurry b') →
      Measurable (Function.uncurry c) → Measurable (Function.uncurry c') →
      ∀ B : ℝ, 0 ≤ B →
      (∀ x z, ‖b x z‖ ≤ B) → (∀ x z, ‖b' x z‖ ≤ B) →
      (∀ x z, ‖c x z‖ ≤ B) → (∀ x z, ‖c' x z‖ ≤ B) →
      (∀ x : (Space d × Space d) × (Space d × Space d),
        (∃ z, capPairAmplitude η b b' x.1 z ≠ 0) →
        (∃ z, capPairAmplitude θ c c' x.2 z ≠ 0) →
        (‖(x.1.1-x.1.2)-d₁‖+δ*‖d₁‖)+(‖(x.2.1-x.2.2)-d₂‖+δ*‖d₂‖) ≤ τ/2) →
      ∀ M M' P P' : ℝ,
      ‖endpointCapCrossTerm μ μ' ν ν' M M' P P' v Ψ b b' c c' η θ‖ ≤
        |(M⁻¹*M'⁻¹)*(P⁻¹*P'⁻¹)| *
          ((B*B)*(B*B)*A*((sphereMeasure d).real univ)^2*
            ((μ.prod μ').prod (ν.prod ν')).real univ*R^(-T)) := by
  let X := (Space d × Space d) × (Space d × Space d)
  obtain ⟨A,hA,hmain⟩ := longitudinal_discarded_cap_term_bound (X := X)
    φ Ψ hφ hΨ hpos hzero hW hΨW hz hα T
  refine ⟨A,hA,?_⟩
  intro μ μ' ν ν' _ _ _ _ R hR v τ δ hδ hfreq w₁ w₂ d₁ d₂ hbad
    η θ hη hθ hηnorm hθnorm hcap₁ hcap₂ b b' c c' hb hb' hc hc'
    B hB hbB hb'B hcB hc'B herr M M' P P'
  let μ₄ := (μ.prod μ').prod (ν.prod ν')
  let a₁ : X → Sphere d → ℂ := fun x z => capPairAmplitude η b b' x.1 z
  let a₂ : X → Sphere d → ℂ := fun x z => capPairAmplitude θ c c' x.2 z
  have ha₁ : Measurable (Function.uncurry a₁) :=
    (capPairAmplitude_measurable η hη b b' hb hb').comp
      (measurable_fst.fst.prodMk measurable_snd)
  have ha₂ : Measurable (Function.uncurry a₂) :=
    (capPairAmplitude_measurable θ hθ c c' hc hc').comp
      (measurable_fst.snd.prodMk measurable_snd)
  have hb₁ (x : X) (z : Sphere d) : ‖a₁ x z‖ ≤ B*B := by
    simpa only [one_mul] using capPairAmplitude_norm_le η b b' zero_le_one hB hηnorm hbB hb'B x.1 z
  have hb₂ (x : X) (z : Sphere d) : ‖a₂ x z‖ ≤ B*B := by
    simpa only [one_mul] using capPairAmplitude_norm_le θ c c' zero_le_one hB hθnorm hcB hc'B x.2 z
  have hh := hmain μ₄ R hR v τ δ hδ hfreq w₁ w₂ d₁ d₂ hbad
    (fun x => x.1.1-x.1.2) (fun x => x.2.1-x.2.2) (by fun_prop) (by fun_prop)
    a₁ a₂ ha₁ ha₂
    (fun x z hz => capPairAmplitude_cap_support η b b' w₁ δ hcap₁ x.1 z hz)
    (fun x z hz => capPairAmplitude_cap_support θ c c' w₂ δ hcap₂ x.2 z hz)
    herr (B*B) (B*B) (mul_nonneg hB hB) (mul_nonneg hB hB) hb₁ hb₂
  rw [endpointCapCrossTerm_four_point,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
theorem dyadic_longitudinal_cross_term {d : ℕ}
    (φ : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ t, Ψ t ≤ W) (hz : ∀ t, 4 < t → Ψ t = 0)
    {α : ℝ} (hα : 0 < α) (T : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Q₁ Q₂ : DyadicCube d), 0 < Q₁.side → 0 < Q₂.side →
      ∀ (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      ∀ (j : ℕ) (row col : List (Fin d → Bool) × List (Fin d → Bool)),
      row.1.length = j → col.1.length = j → row.2.length = j → col.2.length = j →
      ∀ R : ℝ, 1 ≤ R → ∀ v τ δ : ℝ, 0 ≤ δ → 4*Real.pi*R^α ≤ (2 : ℝ)^v*τ →
      (2*Real.sqrt d*(Q₁.side/(2 : ℝ)^j)+8*δ*(Real.sqrt d*Q₁.side))+
        (2*Real.sqrt d*(Q₂.side/(2 : ℝ)^j)+8*δ*(Real.sqrt d*Q₂.side)) ≤ τ/2 →
      ∀ (w₁ w₂ : Sphere d),
      τ < |inner ℝ (w₁ : Space d) ((Q₁.descendant row.1).center-(Q₁.descendant col.1).center)+
        inner ℝ (w₂ : Space d) ((Q₂.descendant row.2).center-(Q₂.descendant col.2).center)| →
      ∀ (η θ : Sphere d → ℝ), Measurable η → Measurable θ →
      (∀ z, |η z| ≤ 1) → (∀ z, |θ z| ≤ 1) →
      (∀ z, η z ≠ 0 → ‖(z : Space d)-(w₁ : Space d)‖ ≤ δ) →
      (∀ z, θ z ≠ 0 → ‖(z : Space d)-(w₂ : Space d)‖ ≤ δ) →
      ∀ (b c : Space d → Sphere d → ℂ),
      Measurable (Function.uncurry b) → Measurable (Function.uncurry c) →
      ∀ B : ℝ, 0 ≤ B → (∀ x z, ‖b x z‖ ≤ B) → (∀ x z, ‖c x z‖ ≤ B) →
      ∀ M₁ M₂ : ℝ,
      ‖endpointCapCrossTerm (μ.restrict (Q₁.descendant row.1).carrier)
        (μ.restrict (Q₁.descendant col.1).carrier) (ν.restrict (Q₂.descendant row.2).carrier)
        (ν.restrict (Q₂.descendant col.2).carrier) M₁ M₁ M₂ M₂ v Ψ b b c c η θ‖ ≤
      |(M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹)| *
        ((B*B)*(B*B)*A*((sphereMeasure d).real univ)^2*
          (((μ.restrict (Q₁.descendant row.1).carrier).prod
            (μ.restrict (Q₁.descendant col.1).carrier)).prod
            ((ν.restrict (Q₂.descendant row.2).carrier).prod
              (ν.restrict (Q₂.descendant col.2).carrier))).real univ*R^(-T)) := by
  obtain ⟨A,hA,hmain⟩ := longitudinal_endpoint_cross_term φ Ψ hφ hΨ hpos hzero hW hΨW hz hα T
  refine ⟨A,hA,?_⟩
  intro Q₁ Q₂ hQ₁ hQ₂ μ ν _ _ j row col hr₁ hc₁ hr₂ hc₂ R hR v τ δ hδ hfreq
    herr w₁ w₂ hbad η θ hη hθ hηbound hθbound hηcap hθcap b c hb hc B hB hbB hcB M₁ M₂
  rw [endpointCapCrossTerm_cellSymbols]
  apply hmain _ _ _ _ R hR v τ δ hδ hfreq w₁ w₂
    ((Q₁.descendant row.1).center-(Q₁.descendant col.1).center)
    ((Q₂.descendant row.2).center-(Q₂.descendant col.2).center) hbad
    η θ hη hθ hηbound hθbound hηcap hθcap
    _ _ _ _ (cellSymbol_measurable _ b hb) (cellSymbol_measurable _ b hb)
    (cellSymbol_measurable _ c hc) (cellSymbol_measurable _ c hc) B hB
    (cellSymbol_bound _ b hB hbB) (cellSymbol_bound _ b hB hbB)
    (cellSymbol_bound _ c hB hcB) (cellSymbol_bound _ c hB hcB)
  intro x hx₁ hx₂
  have he₁ := (cellCapPair_displacement_bounds Q₁ hQ₁ row.1 col.1 hr₁ hc₁ η b b x.1 hδ hx₁).2
  have he₂ := (cellCapPair_displacement_bounds Q₂ hQ₂ row.2 col.2 hr₂ hc₂ θ c c x.2 hδ hx₂).2
  have hδ₁ : 0 ≤ δ*‖(Q₁.descendant row.1).center-(Q₁.descendant col.1).center‖ := by positivity
  have hδ₂ : 0 ≤ δ*‖(Q₂.descendant row.2).center-(Q₂.descendant col.2).center‖ := by positivity
  nlinarith
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
theorem endpointCapCrossTerm_swap {d : ℕ}
    (μ μ' ν ν' : Measure (Space d)) (M M' P P' v : ℝ) (Ψ : ℝ → ℝ)
    (b b' c c' : Space d → Sphere d → ℂ) (η θ : Sphere d → ℝ) :
    endpointCapCrossTerm μ μ' ν ν' M M' P P' v Ψ b b' c c' η θ =
      endpointCapCrossTerm ν ν' μ μ' P P' M M' v Ψ c c' b b' θ η := by
  unfold endpointCapCrossTerm
  apply integral_congr_ae
  filter_upwards with r
  rw [← integral_prod_swap]
  apply integral_congr_ae
  filter_upwards with z
  dsimp only [Prod.swap]
  simp only [star_mul]
  ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
theorem four_restrictions_mass_le_one {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s₁ s₂ : Set X) (t₁ t₂ : Set Y) :
    (((μ.restrict s₁).prod (μ.restrict s₂)).prod
      ((ν.restrict t₁).prod (ν.restrict t₂))).real univ ≤ 1 := by
  have hle : ((μ.restrict s₁).prod (μ.restrict s₂)).prod
      ((ν.restrict t₁).prod (ν.restrict t₂)) ≤ (μ.prod μ).prod (ν.prod ν) :=
    Measure.prod_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  have ht : (((μ.restrict s₁).prod (μ.restrict s₂)).prod
      ((ν.restrict t₁).prod (ν.restrict t₂))) univ ≤ 1 := by
    simpa using hle univ
  exact (ENNReal.toReal_mono (by simp) ht).trans_eq (by simp)
theorem dyadic_failed_tests_bound
    (hpublished : PublishedGnomonicSurface) (n m : ℕ) (hn : 1 ≤ n)
    (φ : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ t, Ψ t ≤ W)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4)
    {α : ℝ} (hα : 0 < α) (T : ℝ) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 < C ∧
      ∀ (Q₁ Q₂ : DyadicCube (n+2)), 0 < Q₁.side → Q₂.side = Q₁.side →
      ∀ (μ ν : Measure (Space (n+2))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ∀ (j : ℕ) (row col : List (Fin (n+2) → Bool) × List (Fin (n+2) → Bool)),
      row.1.length = j → col.1.length = j → row.2.length = j → col.2.length = j →
      ∀ R : ℝ, 1 ≤ R → ∀ (v τ δ H B D : ℝ), 0 < τ → 0 < δ → δ ≤ 1/2 →
      0 ≤ H → 0 ≤ B → 1 ≤ D → δ⁻¹ ≤ D →
      Real.sqrt (n+2 : ℕ)*Q₁.side ≤ (τ/4)*D →
      2*Real.sqrt (n+2 : ℕ)*(Q₁.side/(2 : ℝ)^j)+8*δ*(Real.sqrt (n+2 : ℕ)*Q₁.side) ≤ τ/4 →
      4*Real.pi*R^α ≤ (2 : ℝ)^v*τ →
      ∀ (M₁ M₂ : ℝ), 0 < M₁ → 0 < M₂ →
      ∀ (w₁ w₂ : Sphere (n+2)) (η θ : Sphere (n+2) → ℝ),
      ChartCapControl m η (w₁ : Space (n+2)) δ H →
      ChartCapControl m θ (w₂ : Space (n+2)) δ H →
      ∀ (b c : Space (n+2) → Sphere (n+2) → ℂ),
      ChartSymbolControl m b B D → ChartSymbolControl m c B D →
      ¬retainedDyadicEdge Q₁ Q₂ w₁ w₂ τ row col →
      ‖endpointCapCrossTerm (μ.restrict (Q₁.descendant row.1).carrier)
        (μ.restrict (Q₁.descendant col.1).carrier) (ν.restrict (Q₂.descendant row.2).carrier)
        (ν.restrict (Q₂.descendant col.2).carrier) M₁ M₁ M₂ M₂ v Ψ b b c c η θ‖ ≤
      |(M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹)| *
        (A*(4^m*H*B*B)*(B*B)*(sphereMeasure (n+2)).real univ) *
          (16*D/((2 : ℝ)^v*τ))^m*(4*W) +
      |(M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹)| *
        ((B*B)*(B*B)*C*((sphereMeasure (n+2)).real univ)^2*R^(-T)) := by
  obtain ⟨A,hA,hperp⟩ := dyadic_perpendicular_cross_term hpublished n m hn
  have hz : ∀ t, 4 < t → Ψ t = 0 := by
    intro t ht
    by_contra hne
    exact (not_lt_of_ge (hsupp t hne).2.le) ht
  obtain ⟨C,hC,hlong⟩ := dyadic_longitudinal_cross_term φ Ψ hφ hΨ hpos hzero hW hΨW hz hα T
  refine ⟨A,C,hA,hC,?_⟩
  intro Q₁ Q₂ hQ hside μ ν _ _ j row col hr₁ hc₁ hr₂ hc₂ R hR v τ δ H B D
    hτ hδ hδsmall hH hB hD hδD hnorm herr hfreq M₁ M₂ hM₁ hM₂ w₁ w₂ η θ hη hθ b c hb hc hbad
  let EP := |(M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹)| *
    (A*(4^m*H*B*B)*(B*B)*(sphereMeasure (n+2)).real univ) *
      (16*D/((2 : ℝ)^v*τ))^m*(4*W)
  let EL := |(M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹)| *
    ((B*B)*(B*B)*C*((sphereMeasure (n+2)).real univ)^2*R^(-T))
  have hEP : 0 ≤ EP := by dsimp [EP]; positivity
  have hEL : 0 ≤ EL := by dsimp [EL]; positivity
  have herr' : 2*Real.sqrt (n+2 : ℕ)*(Q₁.side/(2 : ℝ)^j)+
      8*δ*(Real.sqrt (n+2 : ℕ)*Q₁.side) ≤ τ/2 := by linarith
  have hbad' : ¬retainedDyadicEdge Q₁ Q₂ w₁ w₂ τ col row :=
    fun he => hbad ((retainedDyadicEdge_symm Q₁ Q₂ w₁ w₂ τ row col).mpr he)
  by_cases hfirst : ‖perpendicularPart (w₁ : Space (n+2))
      ((Q₁.descendant row.1).center-(Q₁.descendant col.1).center)‖ ≤ τ
  · by_cases hsecond : ‖perpendicularPart (w₂ : Space (n+2))
        ((Q₂.descendant row.2).center-(Q₂.descendant col.2).center)‖ ≤ τ
    · have hthird : τ < |inner ℝ (w₁ : Space (n+2))
          ((Q₁.descendant row.1).center-(Q₁.descendant col.1).center)+
          inner ℝ (w₂ : Space (n+2))
          ((Q₂.descendant row.2).center-(Q₂.descendant col.2).center)| := by
        apply lt_of_not_ge
        intro hle
        exact hbad' ⟨hfirst,hsecond,hle⟩
      have he := hlong Q₁ Q₂ hQ (hside.symm ▸ hQ) μ ν j row col hr₁ hc₁ hr₂ hc₂
        R hR v τ δ hδ.le hfreq (by rw [hside]; linarith) w₁ w₂ hthird
        η θ hη.measurable hθ.measurable hη.bound hθ.bound hη.support hθ.support
        b c hb.measurable hc.measurable B hB hb.bound hc.bound M₁ M₂
      have hmass := four_restrictions_mass_le_one μ ν
        (Q₁.descendant row.1).carrier (Q₁.descendant col.1).carrier
        (Q₂.descendant row.2).carrier (Q₂.descendant col.2).carrier
      apply he.trans
      calc
        _ = EL * (((μ.restrict (Q₁.descendant row.1).carrier).prod
          (μ.restrict (Q₁.descendant col.1).carrier)).prod
          ((ν.restrict (Q₂.descendant row.2).carrier).prod
          (ν.restrict (Q₂.descendant col.2).carrier))).real univ := by dsimp [EL]; ring
        _ ≤ EL := mul_le_of_le_one_right hEL hmass
        _ ≤ EP+EL := le_add_of_nonneg_left hEP
    · have he := hperp Q₂ Q₁ (hside.symm ▸ hQ) ν μ j (row.2,row.1) (col.2,col.1)
        hr₂ hc₂ w₂ τ δ H B D hτ hδ hδsmall hH hB hD hδD
        (by simpa only [hside] using hnorm) (by simpa only [hside] using herr')
        (lt_of_not_ge hsecond) θ η hθ hη.measurable hη.bound c b hc hb.measurable hb.bound
        M₂ M₁ v Ψ hM₂ hM₁ hΨ hsupp W hW hΨW
      have hmass := four_restrictions_mass_le_one ν μ
        (Q₂.descendant row.2).carrier (Q₂.descendant col.2).carrier
        (Q₁.descendant row.1).carrier (Q₁.descendant col.1).carrier
      rw [endpointCapCrossTerm_swap]
      apply he.trans
      calc
        _ = EP * (((ν.restrict (Q₂.descendant row.2).carrier).prod
          (ν.restrict (Q₂.descendant col.2).carrier)).prod
          ((μ.restrict (Q₁.descendant row.1).carrier).prod
          (μ.restrict (Q₁.descendant col.1).carrier))).real univ := by
            dsimp [EP]
            rw [mul_comm (M₂⁻¹*M₂⁻¹) (M₁⁻¹*M₁⁻¹)]
            ring
        _ ≤ EP := mul_le_of_le_one_right hEP hmass
        _ ≤ EP+EL := le_add_of_nonneg_right hEL
  · have he := hperp Q₁ Q₂ hQ μ ν j row col hr₁ hc₁ w₁ τ δ H B D
      hτ hδ hδsmall hH hB hD hδD hnorm herr' (lt_of_not_ge hfirst) η θ
      hη hθ.measurable hθ.bound b c hb hc.measurable hc.bound M₁ M₂ v Ψ hM₁ hM₂ hΨ hsupp W hW hΨW
    have hmass := four_restrictions_mass_le_one μ ν
      (Q₁.descendant row.1).carrier (Q₁.descendant col.1).carrier
      (Q₂.descendant row.2).carrier (Q₂.descendant col.2).carrier
    apply he.trans
    calc
      _ = EP * (((μ.restrict (Q₁.descendant row.1).carrier).prod
        (μ.restrict (Q₁.descendant col.1).carrier)).prod
        ((ν.restrict (Q₂.descendant row.2).carrier).prod
        (ν.restrict (Q₂.descendant col.2).carrier))).real univ := by dsimp [EP]; ring
      _ ≤ EP := mul_le_of_le_one_right hEP hmass
      _ ≤ EP+EL := le_add_of_nonneg_right hEL
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory MeasureTheory.Measure
theorem capIncidence_nonneg {d : ℕ} (ρ : Measure (Space d))
    (η : Sphere d → ℝ) (b : Space d → Sphere d → ℂ) (hη : ∀ w, 0 ≤ η w) :
    0 ≤ capIncidence ρ η b :=
  integral_nonneg (fun w => mul_nonneg (hη w) (integral_nonneg (fun _ => sq_nonneg _)))
private theorem pair_transform_sum {d : ℕ} (Q₁ Q₂ : DyadicCube d)
    (μ ν : Measure (Space d)) (M₁ M₂ : ℝ) (b c : Space d → Sphere d → ℂ)
    (A B : Finset (List (Fin d → Bool))) (z : ℝ × (Sphere d × Sphere d)) :
    (∑ row ∈ A ×ˢ B, dyadicPairTransform Q₁ Q₂ μ ν M₁ M₂ b c row z) =
      (∑ p ∈ A, endpointTransform (μ.restrict (Q₁.descendant p).carrier) M₁ b z.1 z.2.1) *
      (∑ q ∈ B, endpointTransform (ν.restrict (Q₂.descendant q).carrier) M₂ c z.1 z.2.2) := by
  simp only [Finset.sum_product, dyadicPairTransform, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory MeasureTheory.Measure
theorem DyadicCube.ineligible_transform_ae_zero {d : ℕ} (Q : DyadicCube d)
    (μ : Measure (Space d)) [IsFiniteMeasure μ] (j : ℕ) (M : ℝ)
    (η : Sphere d → ℝ) (hηm : Measurable η) (hη : ∀ w, 0 ≤ η w)
    (b : Space d → Sphere d → ℂ) (hb : Measurable (Function.uncurry b))
    {B : ℝ} (hB : 0 ≤ B) (hηB : ∀ w, η w ≤ 1) (hbB : ∀ x w, ‖b x w‖ ≤ B)
    (p : List (Fin d → Bool)) (hp : p ∈ Q.occupiedPaths μ j)
    (he : p ∉ Q.eligiblePaths μ j η b) :
    ∀ᵐ w ∂sphereMeasure d, ∀ r, η w ≠ 0 →
      endpointTransform (μ.restrict (Q.descendant p).carrier) M b r w = 0 := by
  have hz : capIncidence (μ.restrict (Q.descendant p).carrier) η b = 0 := by
    apply le_antisymm _ (capIncidence_nonneg _ η b hη)
    apply le_of_not_gt
    intro hpos
    exact he (Finset.mem_filter.mpr ⟨hp,hpos⟩)
  have hzero := capIncidence_zero_transform (μ.restrict (Q.descendant p).carrier)
    η hηm hη b hb zero_le_one hB hηB hbB hz M
  filter_upwards [hzero] with w hw
  intro r hne
  exact hw (lt_of_le_of_ne (hη w) (Ne.symm hne)) r
theorem angularProduct_ae_first {d : ℕ} {v : ℝ} {Ψ : ℝ → ℝ}
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    {p : Sphere d → Prop} (hp : ∀ᵐ w ∂sphereMeasure d, p w) :
    ∀ᵐ z ∂angularProductMeasure d v Ψ, p z.2.1 :=
  quasiMeasurePreserving_snd.ae (quasiMeasurePreserving_fst.ae hp)
theorem angularProduct_ae_second {d : ℕ} {v : ℝ} {Ψ : ℝ → ℝ}
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    {p : Sphere d → Prop} (hp : ∀ᵐ w ∂sphereMeasure d, p w) :
    ∀ᵐ z ∂angularProductMeasure d v Ψ, p z.2.2 :=
  quasiMeasurePreserving_snd.ae (quasiMeasurePreserving_snd.ae hp)
theorem dyadicCapIntegrand_star {d : ℕ} (Q₁ Q₂ : DyadicCube d)
    (μ ν : Measure (Space d)) (M₁ M₂ : ℝ) (b c : Space d → Sphere d → ℂ)
    (η θ : Sphere d → ℝ) (row col : List (Fin d → Bool) × List (Fin d → Bool))
    (z : ℝ × (Sphere d × Sphere d)) :
    star (dyadicCapIntegrand Q₁ Q₂ μ ν M₁ M₂ b c η θ row col z) =
      dyadicCapIntegrand Q₁ Q₂ μ ν M₁ M₂ b c η θ col row z := by
  simp only [dyadicCapIntegrand,star_smul,star_mul,star_star]
  congr 1
  exact mul_comm _ _
theorem dyadicCapIntegrand_row_ineligible {d : ℕ} (Q₁ Q₂ : DyadicCube d)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (j : ℕ) (M₁ M₂ v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    (η θ : Sphere d → ℝ) (hηm : Measurable η) (hθm : Measurable θ)
    (hη : ∀ w, 0 ≤ η w) (hθ : ∀ w, 0 ≤ θ w)
    (hηB : ∀ w, η w ≤ 1) (hθB : ∀ w, θ w ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B) (hcB : ∀ x w, ‖c x w‖ ≤ B)
    (row col : List (Fin d → Bool) × List (Fin d → Bool))
    (hrow : row ∈ Q₁.occupiedPaths μ j ×ˢ Q₂.occupiedPaths ν j)
    (he : row ∉ Q₁.eligiblePaths μ j η b ×ˢ Q₂.eligiblePaths ν j θ c) :
    dyadicCapIntegrand Q₁ Q₂ μ ν M₁ M₂ b c η θ row col =ᵐ[angularProductMeasure d v Ψ] 0 := by
  classical
  rw [Finset.mem_product,not_and_or] at he
  rcases he with hfirst | hsecond
  · have hz := angularProduct_ae_first (v := v) (Ψ := Ψ)
      (Q₁.ineligible_transform_ae_zero μ j M₁ η hηm hη b hb hB hηB hbB row.1
        (Finset.mem_product.mp hrow).1 hfirst)
    filter_upwards [hz] with z hz
    by_cases hzero : η z.2.1 = 0
    · simp [dyadicCapIntegrand,hzero]
    · simp [dyadicCapIntegrand,dyadicPairTransform,hz z.1 hzero]
  · have hz := angularProduct_ae_second (v := v) (Ψ := Ψ)
      (Q₂.ineligible_transform_ae_zero ν j M₂ θ hθm hθ c hc hB hθB hcB row.2
        (Finset.mem_product.mp hrow).2 hsecond)
    filter_upwards [hz] with z hz
    by_cases hzero : θ z.2.2 = 0
    · simp [dyadicCapIntegrand,hzero]
    · simp [dyadicCapIntegrand,dyadicPairTransform,hz z.1 hzero]
theorem dyadicCapIntegrand_col_ineligible {d : ℕ} (Q₁ Q₂ : DyadicCube d)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (j : ℕ) (M₁ M₂ v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    (η θ : Sphere d → ℝ) (hηm : Measurable η) (hθm : Measurable θ)
    (hη : ∀ w, 0 ≤ η w) (hθ : ∀ w, 0 ≤ θ w)
    (hηB : ∀ w, η w ≤ 1) (hθB : ∀ w, θ w ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B) (hcB : ∀ x w, ‖c x w‖ ≤ B)
    (row col : List (Fin d → Bool) × List (Fin d → Bool))
    (hcol : col ∈ Q₁.occupiedPaths μ j ×ˢ Q₂.occupiedPaths ν j)
    (he : col ∉ Q₁.eligiblePaths μ j η b ×ˢ Q₂.eligiblePaths ν j θ c) :
    dyadicCapIntegrand Q₁ Q₂ μ ν M₁ M₂ b c η θ row col =ᵐ[angularProductMeasure d v Ψ] 0 := by
  have hz := dyadicCapIntegrand_row_ineligible Q₁ Q₂ μ ν j M₁ M₂ v Ψ b c hb hc
    η θ hηm hθm hη hθ hηB hθB hB hbB hcB col row hcol he
  filter_upwards [hz] with z hz
  rw [← dyadicCapIntegrand_star,hz]
  exact star_zero _
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
theorem integrated_discarded_sum_bound {X ι κ : Type} [MeasurableSpace X]
    (μ : Measure X) (S : Finset ι) (K : Finset κ) (G : κ → ι → ι → Prop)
    (T : κ → ι → ι → X → ℂ)
    (hT : ∀ k ∈ K, ∀ i ∈ S, ∀ j ∈ S, Integrable (T k i j) μ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ k ∈ K, ∀ i ∈ S, ∀ j ∈ S, ¬G k i j → ‖∫ x, T k i j x ∂μ‖ ≤ ε) :
    ‖(∫ x, ∑ k ∈ K, ∑ i ∈ S, ∑ j ∈ S, T k i j x ∂μ) -
      (∫ x, ∑ k ∈ K, ∑ i ∈ S, ∑ j ∈ S,
        if G k i j then T k i j x else 0 ∂μ)‖ ≤ (K.card : ℝ)*S.card*S.card*ε := by
  classical
  have hfull : (∫ x, ∑ k ∈ K, ∑ i ∈ S, ∑ j ∈ S, T k i j x ∂μ) =
      ∑ k ∈ K, ∑ i ∈ S, ∑ j ∈ S, ∫ x, T k i j x ∂μ := by
    rw [integral_finsetSum _ (fun k hk =>
      integrable_finsetSum _ (fun i hi => integrable_finsetSum _ (hT k hk i hi)))]
    apply Finset.sum_congr rfl
    intro k hk
    rw [integral_finsetSum _ (fun i hi => integrable_finsetSum _ (hT k hk i hi))]
    apply Finset.sum_congr rfl
    intro i hi
    exact integral_finsetSum _ (hT k hk i hi)
  have hpart (k : κ) (hk : k ∈ K) (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
      Integrable (fun x => if G k i j then T k i j x else 0) μ := by
    by_cases h : G k i j
    · simpa only [if_pos h] using hT k hk i hi j hj
    · simp only [if_neg h]
      exact integrable_zero _ _ _
  have hkept : (∫ x, ∑ k ∈ K, ∑ i ∈ S, ∑ j ∈ S,
        if G k i j then T k i j x else 0 ∂μ) =
      ∑ k ∈ K, ∑ i ∈ S, ∑ j ∈ S, if G k i j then (∫ x, T k i j x ∂μ) else 0 := by
    rw [integral_finsetSum _ (fun k hk =>
      integrable_finsetSum _ (fun i hi => integrable_finsetSum _ (hpart k hk i hi)))]
    apply Finset.sum_congr rfl
    intro k hk
    rw [integral_finsetSum _ (fun i hi => integrable_finsetSum _ (hpart k hk i hi))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum _ (hpart k hk i hi)]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  rw [hfull,hkept,← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ k ∈ K, ∑ i ∈ S, ∑ j ∈ S, ε := by
      apply Finset.sum_le_sum
      intro k hk
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i hi
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j hj
      by_cases h : G k i j
      · simpa only [if_pos h,sub_self,norm_zero] using hε
      · simpa only [if_neg h,sub_zero] using herr k hk i hi j hj h
    _ = _ := by simp [mul_assoc]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
theorem dyadic_localization_error
    (hpublished : PublishedGnomonicSurface) (n m : ℕ) (hn : 1 ≤ n)
    (φ : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ t, Ψ t ≤ W)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4)
    {α : ℝ} (hα : 0 < α) (T : ℝ) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 < C ∧
      ∀ (Q₁ Q₂ : DyadicCube (n+2)), 0 < Q₁.side → Q₂.side = Q₁.side →
      ∀ (μ ν : Measure (Space (n+2))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ∀ (j : ℕ) (R : ℝ), 1 ≤ R → ∀ (v τ δ H B D : ℝ), 0 < τ → 0 < δ → δ ≤ 1/2 →
      0 ≤ H → 0 ≤ B → 1 ≤ D → δ⁻¹ ≤ D →
      Real.sqrt (n+2 : ℕ)*Q₁.side ≤ (τ/4)*D →
      2*Real.sqrt (n+2 : ℕ)*(Q₁.side/(2 : ℝ)^j)+8*δ*(Real.sqrt (n+2 : ℕ)*Q₁.side) ≤ τ/4 →
      4*Real.pi*R^α ≤ (2 : ℝ)^v*τ →
      ∀ (M₁ M₂ : ℝ), 0 < M₁ → 0 < M₂ →
      ∀ {κ : Type} (K : Finset κ) (w : κ → Sphere (n+2)) (η : κ → Sphere (n+2) → ℝ),
      (∀ k ∈ K, ChartCapControl m (η k) (w k : Space (n+2)) δ H) →
      (∀ k ∈ K, ∀ z, 0 ≤ η k z) →
      ∀ (b c : Space (n+2) → Sphere (n+2) → ℂ),
      ChartSymbolControl m b B D → ChartSymbolControl m c B D →
      ∀ [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)],
      let S := Q₁.occupiedPaths μ j ×ˢ Q₂.occupiedPaths ν j
      let G := fun k : κ × κ => eligibleDyadicEdge Q₁ Q₂
        (Q₁.eligiblePaths μ j (η k.1) b) (Q₂.eligiblePaths ν j (η k.2) c)
        (w k.1) (w k.2) τ
      let F := fun k : κ × κ => dyadicCapIntegrand Q₁ Q₂ μ ν M₁ M₂ b c (η k.1) (η k.2)
      ‖(∫ z, ∑ k ∈ K ×ˢ K, ∑ row ∈ S, ∑ col ∈ S, F k row col z ∂angularProductMeasure (n+2) v Ψ) -
        (∫ z, ∑ k ∈ K ×ˢ K, ∑ row ∈ S, ∑ col ∈ S,
          if G k row col then F k row col z else 0 ∂angularProductMeasure (n+2) v Ψ)‖ ≤
        (K.card : ℝ)^2*(S.card : ℝ)^2 *
        (|(M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹)| *
          (A*(4^m*H*B*B)*(B*B)*(sphereMeasure (n+2)).real univ) *
            (16*D/((2 : ℝ)^v*τ))^m*(4*W) +
        |(M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹)| *
          ((B*B)*(B*B)*C*((sphereMeasure (n+2)).real univ)^2*R^(-T))) := by
  obtain ⟨A,C,hA,hC,hfailed⟩ := dyadic_failed_tests_bound hpublished n m hn φ Ψ
    hφ hΨ hpos hzero hW hΨW hsupp hα T
  refine ⟨A,C,hA,hC,?_⟩
  intro Q₁ Q₂ hQ hside μ ν _ _ j R hR v τ δ H B D hτ hδ hδsmall
    hH hB hD hδD hnorm herr hfreq M₁ M₂ hM₁ hM₂ κ K w η hcap hη b c hb hc _
  dsimp only
  let S := Q₁.occupiedPaths μ j ×ˢ Q₂.occupiedPaths ν j
  let G := fun k : κ × κ => eligibleDyadicEdge Q₁ Q₂
    (Q₁.eligiblePaths μ j (η k.1) b) (Q₂.eligiblePaths ν j (η k.2) c)
    (w k.1) (w k.2) τ
  let F := fun k : κ × κ => dyadicCapIntegrand Q₁ Q₂ μ ν M₁ M₂ b c (η k.1) (η k.2)
  let ε := |(M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹)| *
    (A*(4^m*H*B*B)*(B*B)*(sphereMeasure (n+2)).real univ) *
      (16*D/((2 : ℝ)^v*τ))^m*(4*W) +
    |(M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹)| *
      ((B*B)*(B*B)*C*((sphereMeasure (n+2)).real univ)^2*R^(-T))
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hi (k : κ × κ) (hk : k ∈ K ×ˢ K) (row : _) (_hr : row ∈ S)
      (col : _) (_hc : col ∈ S) : Integrable (F k row col) (angularProductMeasure (n+2) v Ψ) := by
    obtain ⟨hk₁,hk₂⟩ := Finset.mem_product.mp hk
    exact dyadicCapIntegrand_integrable Q₁ Q₂ μ ν M₁ M₂ v Ψ hM₁ hM₂ b c
      hb.measurable hc.measurable (η k.1) (η k.2) (hcap k.1 hk₁).measurable
      (hcap k.2 hk₂).measurable (hcap k.1 hk₁).bound (hcap k.2 hk₂).bound
      hB hb.bound hc.bound row col
  have he (k : κ × κ) (hk : k ∈ K ×ˢ K) (row : _) (hr : row ∈ S)
      (col : _) (hcol : col ∈ S) (hbad : ¬G k row col) :
      ‖∫ z, F k row col z ∂angularProductMeasure (n+2) v Ψ‖ ≤ ε := by
    obtain ⟨hk₁,hk₂⟩ := Finset.mem_product.mp hk
    have hη₁ := hcap k.1 hk₁
    have hη₂ := hcap k.2 hk₂
    have hηB₁ : ∀ z, η k.1 z ≤ 1 := fun z => (le_abs_self _).trans (hη₁.bound z)
    have hηB₂ : ∀ z, η k.2 z ≤ 1 := fun z => (le_abs_self _).trans (hη₂.bound z)
    by_cases hrow : row ∈ Q₁.eligiblePaths μ j (η k.1) b ×ˢ Q₂.eligiblePaths ν j (η k.2) c
    · by_cases hcol' : col ∈ Q₁.eligiblePaths μ j (η k.1) b ×ˢ Q₂.eligiblePaths ν j (η k.2) c
      · have hg : ¬retainedDyadicEdge Q₁ Q₂ (w k.1) (w k.2) τ row col :=
          fun h => hbad ⟨hrow,hcol',h⟩
        have hlen₁ (p : _) (hp : p ∈ Q₁.occupiedPaths μ j) : p.length = j :=
          (mem_cubePaths _ _ _).mp (Finset.mem_filter.mp hp).1
        have hlen₂ (p : _) (hp : p ∈ Q₂.occupiedPaths ν j) : p.length = j :=
          (mem_cubePaths _ _ _).mp (Finset.mem_filter.mp hp).1
        dsimp only [F]
        rw [integral_dyadicCapIntegrand Q₁ Q₂ μ ν M₁ M₂ v Ψ hM₁ hM₂ b c
          hb.measurable hc.measurable (η k.1) (η k.2) hη₁.measurable hη₂.measurable
          hη₁.bound hη₂.bound hB hb.bound hc.bound]
        exact hfailed Q₁ Q₂ hQ hside μ ν j row col
          (hlen₁ _ (Finset.mem_product.mp hr).1) (hlen₁ _ (Finset.mem_product.mp hcol).1)
          (hlen₂ _ (Finset.mem_product.mp hr).2) (hlen₂ _ (Finset.mem_product.mp hcol).2)
          R hR v τ δ H B D hτ hδ hδsmall hH hB hD hδD hnorm herr hfreq
          M₁ M₂ hM₁ hM₂ (w k.1) (w k.2) (η k.1) (η k.2) hη₁ hη₂ b c hb hc hg
      · have hz := dyadicCapIntegrand_col_ineligible Q₁ Q₂ μ ν j M₁ M₂ v Ψ b c
          hb.measurable hc.measurable (η k.1) (η k.2) hη₁.measurable hη₂.measurable
          (hη k.1 hk₁) (hη k.2 hk₂) hηB₁ hηB₂ hB hb.bound hc.bound row col hcol hcol'
        rw [integral_congr_ae hz]
        simpa only [Pi.zero_apply,integral_zero,norm_zero] using hε
    · have hz := dyadicCapIntegrand_row_ineligible Q₁ Q₂ μ ν j M₁ M₂ v Ψ b c
        hb.measurable hc.measurable (η k.1) (η k.2) hη₁.measurable hη₂.measurable
        (hη k.1 hk₁) (hη k.2 hk₂) hηB₁ hηB₂ hB hb.bound hc.bound row col hr hrow
      rw [integral_congr_ae hz]
      simpa only [Pi.zero_apply,integral_zero,norm_zero] using hε
  have hmain := integrated_discarded_sum_bound (angularProductMeasure (n+2) v Ψ)
    S (K ×ˢ K) G F hi hε he
  dsimp only [S,ε] at hmain
  convert hmain using 1
  simp only [Finset.card_product,Nat.cast_mul]
  ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
theorem dyadic_graph_energy_step
    (hpublished : PublishedGnomonicSurface) (n m : ℕ) (hn : 1 ≤ n)
    (φ : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ t, Ψ t ≤ W)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4)
    {α : ℝ} (hα : 0 < α) (T : ℝ) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 < C ∧
      ∀ (Q₁ Q₂ : DyadicCube (n+2)), 0 < Q₁.side → Q₂.side = Q₁.side →
      ∀ (μ ν : Measure (Space (n+2))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ∀ (j : ℕ) (R : ℝ), 1 ≤ R → ∀ (v τ δ H B D : ℝ), 0 < τ → 0 < δ → δ ≤ 1/2 →
      0 ≤ H → 0 ≤ B → 1 ≤ D → δ⁻¹ ≤ D →
      Real.sqrt (n+2 : ℕ)*Q₁.side ≤ (τ/4)*D →
      2*Real.sqrt (n+2 : ℕ)*(Q₁.side/(2 : ℝ)^j)+8*δ*(Real.sqrt (n+2 : ℕ)*Q₁.side) ≤ τ/4 →
      4*Real.pi*R^α ≤ (2 : ℝ)^v*τ →
      ∀ (Ma₁ Ma₂ Mp₁ Mp₂ a p : ℝ), 0 < Ma₁ → 0 < Ma₂ → 0 < Mp₁ → 0 < Mp₂ →
      ∀ {κ : Type} (K : Finset κ) (w : κ → Sphere (n+2)) (η : κ → Sphere (n+2) → ℝ),
      (∀ k ∈ K, ChartCapControl m (η k) (w k : Space (n+2)) δ H) →
      (∀ k ∈ K, ∀ z, 0 ≤ η k z) → (∀ z, ∑ k ∈ K, η k z = 1) →
      ∀ (b c : Space (n+2) → Sphere (n+2) → ℂ),
      ChartSymbolControl m b B D → ChartSymbolControl m c B D →
      ∀ (g₁ g₂ L C₁ C₂ : ℕ), g₁ ≤ j → g₂ ≤ j →
      4*τ*((2 : ℝ)^j/Q₁.side) ≤ L →
      ∀ W₁ W₂ : ℝ,
      2*τ+2*δ*(Real.sqrt (n+2 : ℕ)*(Q₁.side/(2 : ℝ)^g₁)) ≤ W₁ →
      2*τ+2*δ*(Real.sqrt (n+2 : ℕ)*(Q₂.side/(2 : ℝ)^g₂)) ≤ W₂ →
      (∀ q ∈ Q₁.occupiedPaths μ j, ∀ᵐ x ∂μ.restrict (Q₁.descendant q).carrier,
        ∀ z : Sphere (n+2), b x z ≠ 0 →
          DyadicParallelTest Q₁ (Q₁.occupiedPaths μ j) g₁ q (z : Space (n+2)) W₁ C₁) →
      (∀ q ∈ Q₂.occupiedPaths ν j, ∀ᵐ x ∂ν.restrict (Q₂.descendant q).carrier,
        ∀ z : Sphere (n+2), c x z ≠ 0 →
          DyadicParallelTest Q₂ (Q₂.occupiedPaths ν j) g₂ q (z : Space (n+2)) W₂ C₂) →
      ∀ [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)],
      independentAngularEnergy a v Ψ
        (fun z => endpointTransform (μ.restrict Q₁.carrier) Ma₁ b z.1 z.2)
        (fun z => endpointTransform (ν.restrict Q₂.carrier) Ma₂ c z.1 z.2) ≤
      ((Mp₁/Ma₁)*(Mp₂/Ma₂))^2 *
        ((2 : ℝ)^(((n+2 : ℕ) : ℝ)*(p-a)) *
          ((2*L+1)^(n+2) * min (C₁*2^((n+2)*g₁)) (C₂*2^((n+2)*g₂)) : ℕ) *
          ∑ row ∈ Q₁.occupiedPaths μ j ×ˢ Q₂.occupiedPaths ν j,
            independentAngularEnergy p v Ψ
              (fun z => endpointTransform (μ.restrict (Q₁.descendant row.1).carrier) Mp₁ b z.1 z.2)
              (fun z => endpointTransform (ν.restrict (Q₂.descendant row.2).carrier) Mp₂ c z.1 z.2)) +
        (2 : ℝ)^(((n+2 : ℕ) : ℝ)*(v-a))*((Mp₁/Ma₁)*(Mp₂/Ma₂))^2 *
          capGraphError (n+2) m A C W R T Mp₁ Mp₂ H B D v τ K.card
            (Q₁.occupiedPaths μ j ×ˢ Q₂.occupiedPaths ν j).card := by
  obtain ⟨A,C,hA,hC,hloc⟩ := dyadic_localization_error hpublished n m hn φ Ψ
    hφ hΨ hpos hzero hW hΨW hsupp hα T
  refine ⟨A,C,hA,hC,?_⟩
  intro Q₁ Q₂ hQ hside μ ν _ _ j R hR v τ δ H B D hτ hδ hδsmall
    hH hB hD hδD hnorm herr hfreq Ma₁ Ma₂ Mp₁ Mp₂ a p hMa₁ hMa₂ hMp₁ hMp₂
    κ K w η hcap hη hpart b c hb hc g₁ g₂ L C₁ C₂ hg₁ hg₂ hL W₁ W₂ hw₁ hw₂ hs₁ hs₂ _
  apply independentAngularEnergy_of_localization Q₁ Q₂ hQ hside μ ν Ma₁ Ma₂ Mp₁ Mp₂
    hMa₁ hMa₂ hMp₁ hMp₂ b c hb.measurable hc.measurable hB hb.bound hc.bound K η w
    hη hpart hδ.le (fun k hk z hz => (hcap k hk).support z (ne_of_gt hz))
    hg₁ hg₂ hL hw₁ hw₂ hs₁ hs₂ a p v Ψ
  exact hloc Q₁ Q₂ hQ hside μ ν j R hR v τ δ H B D hτ hδ hδsmall
    hH hB hD hδD hnorm herr hfreq Mp₁ Mp₂ hMp₁ hMp₂ K w η hcap hη b c hb hc
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
theorem dyadic_profile_graph_energy_step
    (hpublished : PublishedGnomonicSurface) (n k : ℕ) (hn : 1 ≤ n)
    (φ : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ t, Ψ t ≤ W)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4)
    {α : ℝ} (hα : 0 < α) (T : ℝ) :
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
      ∀ {ι : Type} (K : Finset ι) (w : ι → Sphere (n+2))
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
            ⌈((2:ℝ)^N)^(PlanarFalconer.height
              (fun j => m₁ ((j:ℝ)/N)-((n+2:ℕ):ℝ)/2*j/N) g₁ p+
                1000*(((n+2:ℕ):ℝ)+1)*σ)⌉₊) →
      (∀ q ∈ (Q₂.descendant Y).occupiedPaths ρ₂ (p-a),
        ∀ᵐ x ∂ρ₂.restrict ((Q₂.descendant Y).descendant q).carrier,
        ∀ z : Sphere (n+2), c x z ≠ 0 →
          DyadicParallelTest (Q₂.descendant Y) ((Q₂.descendant Y).occupiedPaths ρ₂ (p-a))
            (g₂-a) q z W₂
            ⌈((2:ℝ)^N)^(PlanarFalconer.height
              (fun j => m₂ ((j:ℝ)/N)-((n+2:ℕ):ℝ)/2*j/N) g₂ p+
                1000*(((n+2:ℕ):ℝ)+1)*σ)⌉₊) →
      ∀ [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)],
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
        (min (PlanarFalconer.height (fun j => m₁ ((j:ℝ)/N)-((n+2:ℕ):ℝ)/2*j/N) a p)
          (PlanarFalconer.height (fun j => m₂ ((j:ℝ)/N)-((n+2:ℕ):ℝ)/2*j/N) a p)+
        (1000*(((n+2:ℕ):ℝ)+1)+32*(n+2:ℕ))*σ)+4*(((n+2:ℕ):ℝ)+1)*lam)*E +
      (2:ℝ)^(((n+2:ℕ):ℝ)*(v-a)) *
        ((profileModelMass m₁ N p/profileModelMass m₁ N a)*
          (profileModelMass m₂ N p/profileModelMass m₂ N a))^2 *
        capGraphError (n+2) k A C W ((2:ℝ)^N) T
          (profileModelMass m₁ N p) (profileModelMass m₂ N p) H B D v τ K.card
          ((Q₁.descendant X).occupiedPaths ρ₁ (p-a) ×ˢ
            (Q₂.descendant Y).occupiedPaths ρ₂ (p-a)).card := by
  obtain ⟨A,C,hA,hC,hloc⟩ := dyadic_graph_energy_step hpublished n k hn φ Ψ
    hφ hΨ hpos hzero hW hΨW hsupp hα T
  refine ⟨A,C,hA,hC,?_⟩
  intro Q₁ Q₂ hQ₁ hQ₂ ρ₁ ρ₂ N s₁ s₂ lam m₁ m₂ hreg₁ hreg₂ hN
    a p g₁ g₂ σ hap hp hσ hag₁ hgp₁ hgap₁ hag₂ hgp₂ hgap₂ X Y hX hY
    v τ δ H B D hτ hδ hδsmall hH hB hD hδD hnorm herr hfreq hL
    ι K w η hcap hη hpart b c hb hc W₁ W₂ hw₁ hw₂ hs₁ hs₂ _ E hE hchild
  let := hreg₁.probability
  let := hreg₂.probability
  have hside : (Q₂.descendant Y).side = (Q₁.descendant X).side := by
    rw [Q₁.descendant_side,Q₂.descendant_side,hX,hY,hQ₁,hQ₂]
  have hQ : 0 < (Q₁.descendant X).side :=
    Q₁.descendant_side_pos (by rw [hQ₁]; norm_num) X
  have hmass (m : ℝ → ℝ) (j : ℕ) : 0 < profileModelMass m N j := by
    unfold profileModelMass
    positivity
  let F₁ : ℕ → ℝ := fun j => m₁ ((j:ℝ)/N)-((n+2:ℕ):ℝ)/2*j/N
  let F₂ : ℕ → ℝ := fun j => m₂ ((j:ℝ)/N)-((n+2:ℕ):ℝ)/2*j/N
  let C₁ := ⌈((2:ℝ)^N)^(PlanarFalconer.height F₁ g₁ p+1000*(((n+2:ℕ):ℝ)+1)*σ)⌉₊
  let C₂ := ⌈((2:ℝ)^N)^(PlanarFalconer.height F₂ g₂ p+1000*(((n+2:ℕ):ℝ)+1)*σ)⌉₊
  let L := ⌈4*((2:ℝ)^N)^(30*σ)⌉₊
  let degree := (2*L+1)^(n+2) * min (C₁*2^((n+2)*(g₁-a))) (C₂*2^((n+2)*(g₂-a)))
  have hd := profile_graph_degree_two (n+2) F₁ F₂ hN hσ
    hag₁ hgp₁ hgap₁ hag₂ hgp₂ hgap₂
  have hbound := two_profile_graph_contribution_bound Q₁ Q₂ ρ₁ ρ₂ hreg₁ hreg₂ hN
    hap hp X Y hX hY v Ψ b c degree (by positivity) hE hd hchild
  have hraw := hloc (Q₁.descendant X) (Q₂.descendant Y) hQ hside ρ₁ ρ₂
    (p-a) ((2:ℝ)^N) (one_le_pow₀ (by norm_num)) v τ δ H B D
    hτ hδ hδsmall hH hB hD hδD hnorm herr hfreq
    (profileModelMass m₁ N a) (profileModelMass m₂ N a)
    (profileModelMass m₁ N p) (profileModelMass m₂ N p) a p
    (hmass m₁ a) (hmass m₂ a) (hmass m₁ p) (hmass m₂ p)
    K w η hcap hη hpart b c hb hc (g₁-a) (g₂-a) L C₁ C₂
    (Nat.sub_le_sub_right hgp₁ a) (Nat.sub_le_sub_right hgp₂ a)
    hL W₁ W₂ hw₁ hw₂ hs₁ hs₂
  have hadd := add_le_add hbound (le_refl
    ((2:ℝ)^(((n+2:ℕ):ℝ)*(v-a)) *
      ((profileModelMass m₁ N p/profileModelMass m₁ N a)*
        (profileModelMass m₂ N p/profileModelMass m₂ N a))^2 *
      capGraphError (n+2) k A C W ((2:ℝ)^N) T
        (profileModelMass m₁ N p) (profileModelMass m₂ N p) H B D v τ K.card
        ((Q₁.descendant X).occupiedPaths ρ₁ (p-a) ×ˢ
          (Q₂.descendant Y).occupiedPaths ρ₂ (p-a)).card))
  exact hraw.trans (by simpa only [twoProfileGraphContribution,mul_assoc] using hadd)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
theorem finiteEnvelopeMaximum_nonneg {ι : Type} (S : Finset ι) (F : ι → ℝ) :
    0 ≤ finiteEnvelopeMaximum S F :=
  le_csSup ((S.finite_toSet.image F).insert 0).bddAbove (Or.inl rfl)
theorem finiteEnvelopeMaximum_le {ι : Type} (S : Finset ι) (F : ι → ℝ)
    {H : ℝ} (hH : 0 ≤ H) (h : ∀ i ∈ S, F i ≤ H) :
    finiteEnvelopeMaximum S F ≤ H := by
  change sSup (insert (0:ℝ) (F '' (S : Set ι))) ≤ H
  apply csSup_le (show (insert (0:ℝ) (F '' (S : Set ι))).Nonempty from ⟨0,Or.inl rfl⟩)
  intro x hx
  rcases hx with rfl | ⟨i,hi,rfl⟩
  · exact hH
  · exact h i hi
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
 theorem childJetStateMaximum_nonneg (n K L : ℕ) (D : ℝ) (F : Finset PolicyDescriptor)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (X Y : List (Fin (n+2) → Bool)) (j : ℕ) (M a v : ℝ) (Ψ : ℝ → ℝ) :
    0 ≤ childJetStateMaximum n K L D F Q ρ m N σ J i S A X Y j M a v Ψ :=
  finiteEnvelopeMaximum_nonneg _ _
 theorem childJetStateEnvelope_le {n K L : ℕ} (D : ℝ) (F : Finset PolicyDescriptor)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (X Y : List (Fin (n+2) → Bool)) (j : ℕ) (M a v : ℝ) (Ψ : ℝ → ℝ)
    (row : List (Fin (n+2) → Bool) × List (Fin (n+2) → Bool))
    (hrow : row ∈ (Q.descendant X).occupiedPaths ρ j ×ˢ (Q.descendant Y).occupiedPaths ρ j) :
    jetStateEnvelope n K L D F F Q ρ m N σ J i S A
      (ρ.restrict ((Q.descendant X).descendant row.1).carrier)
      (ρ.restrict ((Q.descendant Y).descendant row.2).carrier) M M a v Ψ ≤
    childJetStateMaximum n K L D F Q ρ m N σ J i S A X Y j M a v Ψ := by
  let V : (List (Fin (n+2) → Bool) × List (Fin (n+2) → Bool)) → ℝ := fun c =>
    jetStateEnvelope n K L D F F Q ρ m N σ J i S A
      (ρ.restrict ((Q.descendant X).descendant c.1).carrier)
      (ρ.restrict ((Q.descendant Y).descendant c.2).carrier) M M a v Ψ
  let T := (Q.descendant X).occupiedPaths ρ j ×ˢ (Q.descendant Y).occupiedPaths ρ j
  change V row ≤ sSup (insert 0 (V '' (T : Set _)))
  apply le_csSup ((T.finite_toSet.image V).insert 0).bddAbove
  exact Or.inr ⟨row,hrow,rfl⟩
 theorem childJetStateEnergy_le {n K L : ℕ} {D : ℝ} {F : Finset PolicyDescriptor}
    (Q : DyadicCube (n+2)) (hQ : 0 < Q.side)
    (ρ : Measure (Space (n+2))) [IsFiniteMeasure ρ] (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) {a p : ℕ} (hap : a ≤ p)
    (X Y : List (Fin (n+2) → Bool)) (hX : X.length = a) (hY : Y.length = a)
    (row : List (Fin (n+2) → Bool) × List (Fin (n+2) → Bool))
    (hrow : row ∈ (Q.descendant X).occupiedPaths ρ (p-a) ×ˢ
      (Q.descendant Y).occupiedPaths ρ (p-a))
    {M : ℝ} (hM : 0 < M) (v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (f g : DescriptorJetSymbol n K L F D) :
    jetStateEnergy Q ρ m N σ J i S A
      (ρ.restrict ((Q.descendant X).descendant row.1).carrier)
      (ρ.restrict ((Q.descendant Y).descendant row.2).carrier) M M p v Ψ f g ≤
    ((descriptorJetBound (n+2) K)^K)^2 * ((descriptorJetBound (n+2) K)^K)^2 *
      childJetStateMaximum n K L D (F.filter (fun b => p < descriptorAnchor b))
        Q ρ m N σ J i S A X Y (p-a) M p v Ψ := by
  have hx := Finset.mem_product.mp hrow
  have hxlen : (X++row.1).length = p := by
    rw [List.length_append,hX,(mem_cubePaths _ _ _).mp (Finset.mem_filter.mp hx.1).1]
    omega
  have hylen : (Y++row.2).length = p := by
    rw [List.length_append,hY,(mem_cubePaths _ _ _).mp (Finset.mem_filter.mp hx.2).1]
    omega
  have hstart := jetStateEnergy_le_envelope Q ρ m N σ J i S hF hF hA
    (ρ.restrict ((Q.descendant X).descendant row.1).carrier)
    (ρ.restrict ((Q.descendant Y).descendant row.2).carrier) hM hM p v Ψ f g
  have hremove := jetStateEnvelope_remove_reached (K := K) (L := L) (D := D) F Q hQ ρ m N σ J i S hF hA
    (X++row.1) (Y++row.2) ρ ρ hM hM p v Ψ
  simp only [Q.descendant_append,hxlen,hylen] at hremove
  apply (hstart.trans hremove).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  exact childJetStateEnvelope_le D (F.filter (fun b => p < descriptorAnchor b))
    Q ρ m N σ J i S A X Y (p-a) M p v Ψ row hrow
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
variable {d : ℕ}
theorem profileExcess_zero (Q : DyadicCube d) (ρ : MeasureTheory.Measure (Space d))
    {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam m) :
    profileExcess (d := d) m N 0 = 0 := by
  simp only [profileExcess,Nat.cast_zero,zero_div,mul_zero,sub_zero,hreg.zero]
theorem profileExcess_envelope (Q : DyadicCube d) (ρ : MeasureTheory.Measure (Space d))
    {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam m) (hN : 0 < N)
    {j : ℕ} (hj : j ≤ N) :
    (s-(d:ℝ)/2)*(j:ℝ)/N-((d:ℝ)+4)*lam ≤ profileExcess (d := d) m N j := by
  have hNR : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hu : (j:ℝ)/N ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hNR).mpr (Nat.cast_le.mpr hj)⟩
  have he := hreg.envelope _ hu
  calc
    _ = (s*((j:ℝ)/N)-((d:ℝ)+4)*lam)-((d:ℝ)/2)*(j:ℝ)/N := by ring
    _ ≤ _ := sub_le_sub_right he _
theorem profileExcess_lipschitz (Q : DyadicCube d) (ρ : MeasureTheory.Measure (Space d))
    {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam m) (hN : 0 < N)
    (i j : ℕ) (hi : i ≤ N) (hj : j ≤ N) :
    |profileExcess (d := d) m N i-profileExcess (d := d) m N j| ≤
      (d:ℝ)*|(i:ℝ)-j|/N := by
  have hNR : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hunit (k : ℕ) (hk : k ≤ N) : (k:ℝ)/N ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hNR).mpr (Nat.cast_le.mpr hk)⟩
  have hsorted (i j : ℕ) (hi : i ≤ N) (hj : j ≤ N) (hij : i ≤ j) :
      |profileExcess (d := d) m N i-profileExcess (d := d) m N j| ≤
        (d:ℝ)*((j:ℝ)-i)/N := by
    have huij : (i:ℝ)/N ≤ (j:ℝ)/N :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hNR.le
    have hmij := hreg.monotone (hunit i hi) (hunit j hj) huij
    have hdist := hreg.lipschitz.dist_le_mul ((j:ℝ)/N) (hunit j hj) ((i:ℝ)/N) (hunit i hi)
    simp only [Real.dist_eq,NNReal.coe_natCast,abs_of_nonneg (sub_nonneg.mpr hmij),
      abs_of_nonneg (sub_nonneg.mpr huij)] at hdist
    have hscale : 0 ≤ (d:ℝ)*((j:ℝ)/N-(i:ℝ)/N) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr huij)
    have he : (d:ℝ)*((j:ℝ)-i)/N = (d:ℝ)*((j:ℝ)/N-(i:ℝ)/N) := by ring
    rw [he]
    simp only [profileExcess,mul_div_assoc]
    apply abs_le.mpr
    constructor <;> nlinarith
  rcases le_total i j with hij | hji
  · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hij))]
    convert hsorted i j hi hj hij using 1 <;> (first | rfl | ring)
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hji))]
    exact hsorted j i hj hi hji
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
 theorem profile_near_jetState {n K L : ℕ} {D : ℝ} {F : Finset PolicyDescriptor}
    (Q : DyadicCube (n+2)) (hQ : Q.side = 1) (ρ : Measure (Space (n+2)))
    {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam m) (hN : 0 < N)
    (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) {a p : ℕ} (hap : a ≤ p) (hp : p ≤ N)
    (X Y : List (Fin (n+2) → Bool)) (hX : X.length = a) (hY : Y.length = a)
    (v : ℝ) (Ψ : ℝ → ℝ) [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (f g : DescriptorJetSymbol n K L F D) :
    profileNearEnergy (Q.descendant X) (Q.descendant Y) ρ m N a p v Ψ
      (f.value Q ρ (fun t => m (t/N)) N σ J i S A)
      (g.value Q ρ (fun t => m (t/N)) N σ J i S A) ≤
    ((2*(10*((n+2)+1))+1)^(2*(n+2)):ℕ) *
      ((2:ℝ)^N)^(-2*(profileExcess (d := n+2) m N p-profileExcess (d := n+2) m N a)+
        4*(((n+2:ℕ):ℝ)+1)*lam)*
      (((descriptorJetBound (n+2) K)^K)^2 * ((descriptorJetBound (n+2) K)^K)^2 *
        childJetStateMaximum n K L D (F.filter (fun b => p < descriptorAnchor b))
          Q ρ (fun t => m (t/N)) N σ J i S A X Y (p-a) (profileModelMass m N p) p v Ψ) := by
  let := hreg.probability
  have hbase : 0 ≤ descriptorJetBound (n+2) K := zero_le_one.trans (descriptorJetBound_one_le _ _)
  have hbound : 0 ≤ (descriptorJetBound (n+2) K)^K*A⁻¹ := by positivity
  have hMp : 0 < profileModelMass m N p := by unfold profileModelMass; positivity
  have hchild0 : 0 ≤ ((descriptorJetBound (n+2) K)^K)^2 *
      ((descriptorJetBound (n+2) K)^K)^2 *
        childJetStateMaximum n K L D (F.filter (fun b => p < descriptorAnchor b))
          Q ρ (fun t => m (t/N)) N σ J i S A X Y (p-a) (profileModelMass m N p) p v Ψ :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (childJetStateMaximum_nonneg n K L D _ Q ρ _ N σ J i S A X Y (p-a) _ p v Ψ)
  apply profile_near_reduction Q hQ ρ hreg hN hap hp X Y hX hY v Ψ
    (f.value Q ρ (fun t => m (t/N)) N σ J i S A)
    (g.value Q ρ (fun t => m (t/N)) N σ J i S A)
    (f.value_measurable _ _ _ _ _ _ _ _ _) (g.value_measurable _ _ _ _ _ _ _ _ _)
    hbound hbound
    hchild0
    (f.value_norm_le _ _ _ _ _ _ _ _ hF hA) (g.value_norm_le _ _ _ _ _ _ _ _ hF hA)
  intro row hrow
  exact childJetStateEnergy_le Q (by rw [hQ]; norm_num) ρ (fun t => m (t/N))
    N σ J i S hF hA hap X Y hX hY row hrow hMp v Ψ f g
 theorem profile_jetState_terminal {n K L : ℕ} {D : ℝ} (F : Finset PolicyDescriptor)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2)))
    {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam m) (hN : 0 < N)
    (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) {a q : ℕ} (ha : a ≤ N)
    (X Y : List (Fin (n+2) → Bool)) (hX : X.length = a) (hY : Y.length = a)
    (v : ℝ) (hv : v ≤ (a:ℝ)+100*q) (Ψ : ℝ → ℝ)
    {W : ℝ} (hW : 0 ≤ W) (hΨ : ∀ t, Ψ t ≤ W) (hsupp : ∀ t, 4 < t → Ψ t = 0) :
    jetStateEnvelope n K L D F F Q ρ (fun t => m (t/N)) N σ J i S A
      (ρ.restrict (Q.descendant X).carrier) (ρ.restrict (Q.descendant Y).carrier)
      (profileModelMass m N a) (profileModelMass m N a) a v Ψ ≤
    (4*W*((descriptorJetBound (n+2) K)^K*A⁻¹)^4*(sphereMeasure (n+2)).real univ^2)*
      ((2:ℝ)^N)^(100*((n+2:ℕ):ℝ)*q/N+4*(((n+2:ℕ):ℝ)+1)*lam) := by
  have hbase : 0 ≤ descriptorJetBound (n+2) K := zero_le_one.trans (descriptorJetBound_one_le _ _)
  have hbound : 0 ≤ (descriptorJetBound (n+2) K)^K*A⁻¹ := by positivity
  apply csSup_le (show (jetStateValues n K L D F F Q ρ (fun t => m (t/N)) N σ J i S A
    (ρ.restrict (Q.descendant X).carrier) (ρ.restrict (Q.descendant Y).carrier)
    (profileModelMass m N a) (profileModelMass m N a) a v Ψ).Nonempty from ⟨0,Or.inl rfl⟩)
  intro h hh
  rcases hh with rfl | ⟨f,g,rfl⟩
  · positivity
  · exact profile_angular_terminal Q ρ hreg hN ha X Y hX hY v hv Ψ hW hΨ hsupp hbound
      (f.value Q ρ (fun t => m (t/N)) N σ J i S A)
      (g.value Q ρ (fun t => m (t/N)) N σ J i S A)
      (f.value_norm_le _ _ _ _ _ _ _ _ hF hA) (g.value_norm_le _ _ _ _ _ _ _ _ hF hA)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open PlanarFalconer (PolicyDescriptor)
 theorem jetState_energy_near_far {m K L : ℕ} {Dq : ℝ}
    {F G : Finset PolicyDescriptor}
    (f : DescriptorJetSymbol (m+1) K L F Dq) (g : DescriptorJetSymbol (m+1) K L G Dq)
    (w₀ : Sphere (m+3)) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
    [IsFiniteMeasure ρ] (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) (P₁ P₂ : DyadicCube (m+3))
    (a h : ℕ) (v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)] :
    jetStateEnergy Q ρ (fun s => profile (s/N)) N σ J i S A
      (ρ.restrict P₁.carrier) (ρ.restrict P₂.carrier)
      (profileModelMass profile N a) (profileModelMass profile N a) a v Ψ f g ≤
    profileNearEnergy P₁ P₂ ρ profile N a h v Ψ
      (f.value Q ρ (fun s => profile (s/N)) N σ J i S A)
      (g.value Q ρ (fun s => profile (s/N)) N σ J i S A) +
    ((2:ℝ)^(((m+3:ℕ):ℝ)*(v-a))*(profileModelMass profile N a)⁻¹^4)*
      ∑ row ∈ P₁.occupiedPaths ρ (h-a) ×ˢ P₂.occupiedPaths ρ (h-a),
        ∑ col ∈ P₁.occupiedPaths ρ (h-a) ×ˢ P₂.occupiedPaths ρ (h-a),
          if nearDyadicEdge P₁ P₂ (10*(((m+3:ℕ):ℝ)+1)/(2:ℝ)^h) row col then 0 else
            ‖∫ z, jetStateOriginalKernel f g w₀ Q ρ (fun s => profile (s/N)) N σ J i S A A v Ψ z
              ∂fourPointChildMeasure P₁ P₂ ρ ρ (row.1,col.1) (row.2,col.2)‖ := by
  let Ma := profileModelMass profile N a
  let Mh := profileModelMass profile N h
  let V := P₁.occupiedPaths ρ (h-a) ×ˢ P₂.occupiedPaths ρ (h-a)
  let b := f.value Q ρ (fun s => profile (s/N)) N σ J i S A
  let c := g.value Q ρ (fun s => profile (s/N)) N σ J i S A
  have hB : 0 ≤ (descriptorJetBound (m+3) K)^K*A⁻¹ := mul_nonneg
    (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _) (inv_nonneg.mpr hA.le)
  have hMa : 0 < Ma := by dsimp [Ma,profileModelMass]; positivity
  have hMh : 0 < Mh := by dsimp [Mh,profileModelMass]; positivity
  have hs := profile_energy_near_far P₁ P₂ ρ profile N a h v Ψ b c
    (f.value_measurable _ _ _ _ _ _ _ _ _) (g.value_measurable _ _ _ _ _ _ _ _ _) hB
    (f.value_norm_le _ _ _ _ _ _ _ _ hF hA) (g.value_norm_le _ _ _ _ _ _ _ _ hG hA)
  have hweight : 0 ≤ (Mh⁻¹*Mh⁻¹)*(Mh⁻¹*Mh⁻¹) := by positivity
  have hterm (row col : List (Fin (m+3) → Bool) × List (Fin (m+3) → Bool)) :
      ‖∫ z, dyadicPairTransform P₁ P₂ ρ ρ Mh Mh b c row z *
        star (dyadicPairTransform P₁ P₂ ρ ρ Mh Mh b c col z)
        ∂angularProductMeasure (m+3) v Ψ‖ =
      ((Mh⁻¹*Mh⁻¹)*(Mh⁻¹*Mh⁻¹))*
        ‖∫ z, jetStateOriginalKernel f g w₀ Q ρ (fun s => profile (s/N)) N σ J i S A A v Ψ z
          ∂fourPointChildMeasure P₁ P₂ ρ ρ (row.1,col.1) (row.2,col.2)‖ := by
    rw [dyadic_jetState_original_kernel f g w₀ Q ρ (fun s => profile (s/N)) N σ J i S
      hF hG hA P₁ P₂ hMh v Ψ row col,norm_smul,Real.norm_eq_abs,abs_of_nonneg hweight]
  have hsum :
      (∑ row ∈ V, ∑ col ∈ V,
        if nearDyadicEdge P₁ P₂ (10*(((m+3:ℕ):ℝ)+1)/(2:ℝ)^h) row col then 0 else
          ‖∫ z, dyadicPairTransform P₁ P₂ ρ ρ Mh Mh b c row z *
            star (dyadicPairTransform P₁ P₂ ρ ρ Mh Mh b c col z)
            ∂angularProductMeasure (m+3) v Ψ‖) =
      ((Mh⁻¹*Mh⁻¹)*(Mh⁻¹*Mh⁻¹))*
      ∑ row ∈ V, ∑ col ∈ V,
        if nearDyadicEdge P₁ P₂ (10*(((m+3:ℕ):ℝ)+1)/(2:ℝ)^h) row col then 0 else
          ‖∫ z, jetStateOriginalKernel f g w₀ Q ρ (fun s => profile (s/N)) N σ J i S A A v Ψ z
            ∂fourPointChildMeasure P₁ P₂ ρ ρ (row.1,col.1) (row.2,col.2)‖ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro row _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro col _
    by_cases hn : nearDyadicEdge P₁ P₂ (10*(((m+3:ℕ):ℝ)+1)/(2:ℝ)^h) row col
    · simp only [if_pos hn,mul_zero]
    · simpa only [if_neg hn] using hterm row col
  have hcancel : ((Mh/Ma)^4*(2:ℝ)^(((m+3:ℕ):ℝ)*(v-a)))*
      ((Mh⁻¹*Mh⁻¹)*(Mh⁻¹*Mh⁻¹)) =
      (2:ℝ)^(((m+3:ℕ):ℝ)*(v-a))*Ma⁻¹^4 := by
    field_simp
  change _ ≤ _ + ((Mh/Ma)^4*(2:ℝ)^(((m+3:ℕ):ℝ)*(v-a)))*_ at hs
  rw [hsum,← mul_assoc,hcancel] at hs
  exact hs
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open PlanarFalconer (PolicyDescriptor)
 theorem jetState_energy_near_original_far {m K L a h : ℕ} {Dq : ℝ}
    {F G : Finset PolicyDescriptor}
    (f : DescriptorJetSymbol (m+1) K L F Dq) (g : DescriptorJetSymbol (m+1) K L G Dq)
    (w₀ : Sphere (m+3)) (Q : DyadicCube (m+3)) (hQ : Q.side = 1)
    (ρ : Measure (Space (m+3))) [IsFiniteMeasure ρ]
    (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) (hah : a ≤ h)
    (X Y : List (Fin (m+3) → Bool)) (hX : X.length = a) (hY : Y.length = a)
    (v : ℝ) (Ψ : ℝ → ℝ) [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)] :
    ENNReal.ofReal (jetStateEnergy Q ρ (fun s => profile (s/N)) N σ J i S A
      (ρ.restrict (Q.descendant X).carrier) (ρ.restrict (Q.descendant Y).carrier)
      (profileModelMass profile N a) (profileModelMass profile N a) a v Ψ f g) ≤
    ENNReal.ofReal (profileNearEnergy (Q.descendant X) (Q.descendant Y) ρ profile N a h v Ψ
      (f.value Q ρ (fun s => profile (s/N)) N σ J i S A)
      (g.value Q ρ (fun s => profile (s/N)) N σ J i S A)) +
    ENNReal.ofReal ((2:ℝ)^(((m+3:ℕ):ℝ)*(v-a))*(profileModelMass profile N a)⁻¹^4)*
      ∫⁻ z in farDisplacementRegion (m+3) a h,
        ENNReal.ofReal ‖jetStateOriginalKernel f g w₀ Q ρ (fun s => profile (s/N))
          N σ J i S A A v Ψ z‖
        ∂originalFourPointMeasure (Q.descendant X) (Q.descendant Y) ρ ρ := by
  let V := (Q.descendant X).occupiedPaths ρ (h-a) ×ˢ (Q.descendant Y).occupiedPaths ρ (h-a)
  let kernel := jetStateOriginalKernel f g w₀ Q ρ (fun s => profile (s/N)) N σ J i S A A v Ψ
  let near := nearDyadicEdge (Q.descendant X) (Q.descendant Y)
    (10*(((m+3:ℕ):ℝ)+1)/(2:ℝ)^h)
  have hterm (row col : List (Fin (m+3) → Bool) × List (Fin (m+3) → Bool)) :
      0 ≤ if near row col then 0 else ‖∫ z, kernel z
        ∂fourPointChildMeasure (Q.descendant X) (Q.descendant Y) ρ ρ
          (row.1,col.1) (row.2,col.2)‖ := by split_ifs <;> positivity
  have hsum : ENNReal.ofReal (∑ row ∈ V, ∑ col ∈ V,
      if near row col then 0 else ‖∫ z, kernel z
        ∂fourPointChildMeasure (Q.descendant X) (Q.descendant Y) ρ ρ
          (row.1,col.1) (row.2,col.2)‖) ≤
    ∑ row ∈ V, ∑ col ∈ V, if near row col then 0 else
      ∫⁻ z, ENNReal.ofReal ‖kernel z‖
        ∂fourPointChildMeasure (Q.descendant X) (Q.descendant Y) ρ ρ
          (row.1,col.1) (row.2,col.2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun row _ => Finset.sum_nonneg (fun col _ => hterm row col))]
    apply Finset.sum_le_sum
    intro row _
    rw [ENNReal.ofReal_sum_of_nonneg (fun col _ => hterm row col)]
    apply Finset.sum_le_sum
    intro col _
    by_cases hn : near row col
    · simp only [if_pos hn,ENNReal.ofReal_zero,le_refl]
    · simp only [if_neg hn]
      simpa only [← ofReal_norm] using
        (enorm_integral_le_lintegral_enorm (μ := fourPointChildMeasure
          (Q.descendant X) (Q.descendant Y) ρ ρ (row.1,col.1) (row.2,col.2)) kernel)
  have hfar := originalFourPoint_far_rows_le Q hQ ρ hah X Y hX hY
    (fun z => ENNReal.ofReal ‖kernel z‖)
  have hc : 0 ≤ (2:ℝ)^(((m+3:ℕ):ℝ)*(v-a))*(profileModelMass profile N a)⁻¹^4 := by positivity
  have hn : 0 ≤ profileNearEnergy (Q.descendant X) (Q.descendant Y) ρ profile N a h v Ψ
      (f.value Q ρ (fun s => profile (s/N)) N σ J i S A)
      (g.value Q ρ (fun s => profile (s/N)) N σ J i S A) := by
    unfold profileNearEnergy
    positivity
  have hb := ENNReal.ofReal_le_ofReal (jetState_energy_near_far f g w₀ Q ρ profile N σ J i S
    hF hG hA (Q.descendant X) (Q.descendant Y) a h v Ψ)
  have hsum0 := Finset.sum_nonneg (fun row (_ : row ∈ V) =>
    Finset.sum_nonneg (fun col (_ : col ∈ V) => hterm row col))
  rw [ENNReal.ofReal_add hn (mul_nonneg hc hsum0),ENNReal.ofReal_mul hc] at hb
  exact hb.trans (add_le_add le_rfl (mul_le_mul' le_rfl (hsum.trans hfar)))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem noncomparable_coefficient_common {H W S M c₁ c₂ u v : ℝ}
    (hH : 0 ≤ H) (hW : 0 ≤ W) (hS : 0 ≤ S) (hM : 0 ≤ M)
    (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₁u : c₁ ≤ u) (h₂u : c₂ ≤ u) :
    H*c₁*c₂*M*v+4*W*S*c₁*(2*(max c₁ c₂*M)+S*c₁) ≤
      (H*M*v+4*W*S*(2*M+S))*u^2 := by
  have hm := max_le h₁u h₂u
  calc
    _ ≤ H*u*u*M*v+4*W*S*u*(2*(u*M)+S*u) := by gcongr
    _ = _ := by ring
 theorem normalized_jet_bound_mono {B C A : ℝ} (hB : 0 ≤ B) (hBC : B ≤ C)
    (hA : 0 < A) (K p : ℕ) : (B^K*A⁻¹)^p ≤ (C^K*A⁻¹)^p :=
  pow_le_pow_left₀ (mul_nonneg (pow_nonneg hB _) (inv_nonneg.mpr hA.le))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB hBC K) (inv_nonneg.mpr hA.le)) p
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open PlanarFalconer (PolicyDescriptor)
namespace JetStateFarData
variable {m : ℕ} {B : ℝ}
theorem minimumLength_pos (D : JetStateFarData m B) : 0 < farMinimumLength (m+3) D.h := by
  unfold farMinimumLength
  positivity
theorem base_one (D : JetStateFarData m B) : 1 ≤ (2:ℝ)^D.N := one_le_pow₀ (by norm_num)
theorem list_scale_mono (D : JetStateFarData m B) {C : ℝ} (hCB : C ≤ B) :
    (D.F.card:ℝ)*C*D.Dmask ≤ D.E :=
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCB (Nat.cast_nonneg _))
    (zero_le_one.trans D.Dmask_one)).trans D.list_scale
theorem collisionTerm_mono (D : JetStateFarData m B) (w₀ : Sphere (m+3))
    {C C' : ℝ} (hC : C ≤ C') (b : ℕ) :
    D.collisionTerm w₀ C b ≤ D.collisionTerm w₀ C' b := by
  unfold collisionTerm
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)) (by positivity)
end JetStateFarData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem descriptorDerivativeScale_ge_one (N : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) (L : ℕ) :
    1 ≤ descriptorDerivativeScale N σ L := by
  apply one_le_mul_of_one_le_of_one_le
  · exact Real.one_le_rpow (one_le_pow₀ (by norm_num)) hσ
  · exact le_max_left _ _
theorem uniform_descriptor_global_scale (d K P : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube d) (ρ : Measure (Space d))
      (f : ℝ → ℝ) (J i L : ℕ) (B : Finset PlanarFalconer.PolicyDescriptor)
      (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)),
      B.card ≤ (N+1)^P → (∀ b ∈ B, PlanarFalconer.descriptorLength b ≤ L) →
      (∀ b ∈ B, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z →
        descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ x z : Space d, ∀ k ≤ K,
        ‖iteratedFDeriv ℝ k (fun w => (descriptorAmbientProduct Q ρ f N σ J i B S x w : ℂ)) z‖ ≤
          (descriptorDerivativeScale N σ L)^k := by
  obtain ⟨C,hC,hbound⟩ := descriptorAmbientProduct_complex_global_budget d K
  obtain ⟨N₁,hcount⟩ := descriptor_count_subpower P (half_pos hσ)
  obtain ⟨N₂,hconst⟩ := Regularization.fixed_constant_absorbed (half_pos hσ) (8*C)
  refine ⟨max N₁ N₂,?_⟩
  intro N hN Q ρ f J i L B S hcard hlength hsep x z k hk
  let W := max 1 ((2:ℝ)^L*((2:ℝ)^N)^(-50*σ))
  have hW : 0 ≤ W := (zero_le_one.trans (le_max_left _ _))
  have hc := hcount N ((le_max_left _ _).trans hN) B hcard
  have hC' := hconst N ((le_max_right _ _).trans hN)
  have hs : (B.card:ℝ)*C*(8*W) ≤ descriptorDerivativeScale N σ L := by
    calc
      _ = ((B.card:ℝ)*(8*C))*W := by ring
      _ ≤ (((2:ℝ)^N)^(σ/2)*((2:ℝ)^N)^(σ/2))*W :=
        mul_le_mul_of_nonneg_right (mul_le_mul hc hC' (by positivity) (by positivity)) hW
      _ = descriptorDerivativeScale N σ L := by
        rw [← Real.rpow_add (by positivity),show σ/2+σ/2 = σ by ring]
        rfl
  have hb := hbound Q ρ f N σ J i B S (8*W) (by positivity) hsep
    (fun b hb => descriptorMaskRadius_inv_le N σ b (hlength b hb)) x z k hk
  exact hb.trans (pow_le_pow_left₀ (by positivity) hs k)
end Falconer
end OAI
end

theorem _falc_cut_4_proved : FalcCut4 := {
  t0 := OAI.Falconer.AngularAdmissible.mono
  t1 := OAI.Falconer.ChartSymbolControl.normalized
  t2 := OAI.Falconer.DescriptorJetSymbol.conj_value
  t3 := OAI.Falconer.DescriptorJetSymbol.spatialMultiplier_value
  t4 := OAI.Falconer.DescriptorJetSymbol.value_admissible
  t5 := OAI.Falconer.DescriptorJetSymbol.value_measurable
  t6 := OAI.Falconer.DescriptorJetSymbol.value_norm_le
  t7 := OAI.Falconer.DyadicCube.separated_pairs_lower
  t8 := OAI.Falconer.HasBorelProductPartition.mono_bound
  t9 := OAI.Falconer.JetStateFarData.Dmask_one
  t10 := OAI.Falconer.JetStateFarData.Dq_nonneg
  t11 := OAI.Falconer.JetStateFarData.N_pos
  t12 := OAI.Falconer.JetStateFarData.X_length
  t13 := OAI.Falconer.JetStateFarData.Y_length
  t14 := OAI.Falconer.JetStateFarData.Z_pos
  t15 := OAI.Falconer.JetStateFarData.ah
  t16 := OAI.Falconer.JetStateFarData.band_scale
  t17 := OAI.Falconer.JetStateFarData.base_one
  t18 := OAI.Falconer.JetStateFarData.child_list
  t19 := OAI.Falconer.JetStateFarData.collisionTerm_mono
  t20 := OAI.Falconer.JetStateFarData.ht
  t21 := OAI.Falconer.JetStateFarData.large_frequency
  t22 := OAI.Falconer.JetStateFarData.large_scale
  t23 := OAI.Falconer.JetStateFarData.list_scale_mono
  t24 := OAI.Falconer.JetStateFarData.loss_nonneg
  t25 := OAI.Falconer.JetStateFarData.mask_scale
  t26 := OAI.Falconer.JetStateFarData.minimumLength_pos
  t27 := OAI.Falconer.JetStateFarData.regular
  t28 := OAI.Falconer.JetStateFarData.scale_one
  t29 := OAI.Falconer.JetStateFarData.scale_upper
  t30 := OAI.Falconer.JetStateFarData.separated
  t31 := OAI.Falconer.JetStateFarData.shell_one
  t32 := OAI.Falconer.JetStateFarData.shell_scale
  t33 := OAI.Falconer.JetStateFarData.tN
  t34 := OAI.Falconer.JetStateFarData.unit
  t35 := OAI.Falconer.MaskJetIndex.zero_value
  t36 := OAI.Falconer.MaskJetTerm.derivativeTerm_order
  t37 := OAI.Falconer.MaskJetTerm.derivative_value
  t38 := OAI.Falconer.MaskJetTerm.mulFixed_value
  t39 := OAI.Falconer.MaskJetTerm.value_contDiff
  t40 := OAI.Falconer.Regularization.RegularizedProfileData.cell_mass_upper
  t41 := OAI.Falconer.Regularization.classMeasure_eq_mass_smul
  t42 := OAI.Falconer.Regularization.regularizationTestBad_measurable
  t43 := OAI.Falconer.Regularization.retained_class_mass_sum_le_one
  t44 := OAI.Falconer.Regularization.sourceClass_eq_normalized
  t45 := OAI.Falconer.Regularization.uniform_regularization_test_bad_mass
  t46 := OAI.Falconer.antitone_filteredPushforward
  t47 := OAI.Falconer.borel_product_partition_of_finset
  t48 := OAI.Falconer.borel_product_partition_single
  t49 := OAI.Falconer.childJetStateEnergy_le
  t50 := OAI.Falconer.childJetStateMaximum_nonneg
  t51 := OAI.Falconer.comparableFarRegion_lower
  t52 := OAI.Falconer.comparableFarRegion_measurable
  t53 := OAI.Falconer.comparableLengthBand_measurable
  t54 := OAI.Falconer.descriptorDerivativeScale_ge_one
  t55 := OAI.Falconer.descriptorEndpointGood_graph_test
  t56 := OAI.Falconer.descriptorJetBound_one_le
  t57 := OAI.Falconer.descriptorJetProduct_chartControl
  t58 := OAI.Falconer.descriptorPairWeight_measurable
  t59 := OAI.Falconer.displacement_inverse_expansion
  t60 := OAI.Falconer.dyadic_profile_graph_energy_step
  t61 := OAI.Falconer.exists_controlled_cap_partition
  t62 := OAI.Falconer.exists_jetState_far_band
  t63 := OAI.Falconer.exists_jetState_noncomparable_original_pointwise
  t64 := OAI.Falconer.exists_jetState_original_stationary_power
  t65 := OAI.Falconer.exists_stationary_remainder_order
  t66 := OAI.Falconer.far_band_frequency_mono
  t67 := OAI.Falconer.filteredPushforward_carried
  t68 := OAI.Falconer.filteredPushforward_finite
  t69 := OAI.Falconer.filteredPushforward_mono
  t70 := OAI.Falconer.filteredPushforward_positive
  t71 := OAI.Falconer.filteredPushforward_tail_mass_tendsto
  t72 := OAI.Falconer.finiteEnvelopeMaximum_le
  t73 := OAI.Falconer.finiteEnvelopeMaximum_nonneg
  t74 := OAI.Falconer.finite_product_restriction
  t75 := OAI.Falconer.finite_withDensity_of_bounded
  t76 := OAI.Falconer.independentAngularEnergy_endpoint_remove_factors
  t77 := OAI.Falconer.jetStateEnergy_le_envelope
  t78 := OAI.Falconer.jetStateOriginalKernel_swap
  t79 := OAI.Falconer.jetStateValues_bddAbove
  t80 := OAI.Falconer.jetState_energy_near_original_far
  t81 := OAI.Falconer.leftNoncomparableFar_lower
  t82 := OAI.Falconer.leftNoncomparableFar_measurable
  t83 := OAI.Falconer.lintegral_far_split_bands
  t84 := OAI.Falconer.lintegral_norm_replacement
  t85 := OAI.Falconer.lintegral_norm_restrict_le_of_bound
  t86 := OAI.Falconer.maskedCellDistance_finite
  t87 := OAI.Falconer.maskedStationaryCoefficient_safe
  t88 := OAI.Falconer.mem_validDescriptors
  t89 := OAI.Falconer.mixed_product_uniform_bound_at
  t90 := OAI.Falconer.noncomparable_coefficient_common
  t91 := OAI.Falconer.normalized_jet_bound_mono
  t92 := OAI.Falconer.poleCutoff_support
  t93 := OAI.Falconer.policy_masked_distance_low_band
  t94 := OAI.Falconer.policy_masked_distance_low_frequency
  t95 := OAI.Falconer.positiveCollisionCount_ne_top
  t96 := OAI.Falconer.positiveCollisionCount_terminal
  t97 := OAI.Falconer.profileExcess_envelope
  t98 := OAI.Falconer.profileExcess_lipschitz
  t99 := OAI.Falconer.profileExcess_zero
  t100 := OAI.Falconer.profile_jetState_terminal
  t101 := OAI.Falconer.profile_near_jetState
  t102 := OAI.Falconer.rightNoncomparableFar_lower
  t103 := OAI.Falconer.rightNoncomparableFar_measurable
  t104 := OAI.Falconer.safeStationaryChart_zero
  t105 := OAI.Falconer.separated_cell_distance_bounds
  t106 := OAI.Falconer.shell_regime_of_lower_distance
  t107 := OAI.Falconer.spatialEndpointFamily_measurable
  t108 := OAI.Falconer.spatialEndpointFamily_norm_le
  t109 := OAI.Falconer.spatialFourierCoeff_integrable
  t110 := OAI.Falconer.spatialSharedAmplitude_measurable
  t111 := OAI.Falconer.spatial_fourier_shared_shell_le
  t112 := OAI.Falconer.spatial_inverse_endpoint_separation
  t113 := OAI.Falconer.sqrt_dimension_le
  t114 := OAI.Falconer.stationary_normalized_coefficient_le
  t115 := OAI.Falconer.uniform_all_tests_restoration
  t116 := OAI.Falconer.uniform_descriptor_global_scale
  t117 := OAI.Falconer.uniform_policy_prefix_lowpass
  t118 := OAI.Falconer.uniform_policy_suffix_count
  t119 := OAI.Falconer.withDensity_positive_of_lower
}
end

theorem OMA.solution : OMA.R_wp_falconer_s_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro _c0 _c1 _c2 _c3; exact @_falc_cut_4_proved _c0 _c1 _c2 _c3
