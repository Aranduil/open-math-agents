import OMAReductions.R_wp_falconer_s_conjecture_R2_H2_R2_H2_R1
/-!
-- Source: https://github.com/openai/math/tree/main/lean/OAI/MeasureTheory/Falconer (Apache-2.0)
-- Credit: OpenAI; @laurilehtinen (Lean v4.33.1 proof block B01 H1: F02)
-/
section
open scoped Classical BigOperators
variable [_c0 : FalcCut0]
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
theorem center_coordinate_bound : ∀ (Q : OAI.Falconer.DyadicCube (2 : ℕ)) {x : OAI.Falconer.Space (2 : ℕ)}, x ∈ Q.carrier → ∀ (i : Fin (2 : ℕ)), |x.ofLp i - Q.center.ofLp i| ≤ Q.side / (2 : (fun (x : Fin (2 : ℕ)) => ℝ) i) := _c0.t1
end OAI.Falconer.DyadicCube
namespace OAI.Falconer.Regularization
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem blockClass_leaf_count :     ∀ {d N : ℕ} {L : Finset (OAI.Falconer.Regularization.CellPath d)},
      L ⊆ OAI.Falconer.cubePaths d N →
        ∀ (B : ℕ) (f : OAI.Falconer.Regularization.CellPath d → List ℕ) (K : ℕ) (p : OAI.Falconer.Regularization.CellPath d) {i : ℕ},
          i ≤ K →
            ∀ {P : OAI.Falconer.Regularization.CellPath d},
              P ∈ Finset.image (List.take (OAI.Falconer.Regularization.blockDepth N B i)) (OAI.Falconer.Regularization.classLeaves L (OAI.Falconer.Regularization.blockLabel L N B f K) (OAI.Falconer.Regularization.blockLabel L N B f K p)) →
                have F := OAI.Falconer.Regularization.blockLabel L N B f K;
                have C := OAI.Falconer.Regularization.classLeaves L F (F p);
                OAI.Falconer.Regularization.blockProduct L F N B i p ≤ (OAI.Falconer.Regularization.prefixFiber C (OAI.Falconer.Regularization.blockDepth N B i) P).card ∧ (OAI.Falconer.Regularization.prefixFiber C (OAI.Falconer.Regularization.blockDepth N B i) P).card ≤ (2 : ℕ) ^ i * OAI.Falconer.Regularization.blockProduct L F N B i p := _c0.t25
end OAI.Falconer.Regularization
namespace OAI.Falconer.Regularization
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem blockClass_root_count :     ∀ {d N : ℕ} {L : Finset (OAI.Falconer.Regularization.CellPath d)},
      L ⊆ OAI.Falconer.cubePaths d N →
        ∀ {B : ℕ},
          (0 : ℕ) < B →
            ∀ (f : OAI.Falconer.Regularization.CellPath d → List ℕ) {p : OAI.Falconer.Regularization.CellPath d},
              p ∈ L →
                have K := N / B + (1 : ℕ);
                have F := OAI.Falconer.Regularization.blockLabel L N B f K;
                have C := OAI.Falconer.Regularization.classLeaves L F (F p);
                OAI.Falconer.Regularization.blockProduct L F N B K p ≤ C.card ∧ C.card ≤ (2 : ℕ) ^ K * OAI.Falconer.Regularization.blockProduct L F N B K p := _c0.t26
end OAI.Falconer.Regularization
namespace OAI.Falconer.Regularization
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem blockDepth_antitone : ∀ (N B : ℕ), Antitone (OAI.Falconer.Regularization.blockDepth N B) := _c0.t27
end OAI.Falconer.Regularization
namespace OAI.Falconer.Regularization
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem blockDepth_terminal : ∀ (N : ℕ) {B : ℕ}, (0 : ℕ) < B → OAI.Falconer.Regularization.blockDepth N B (N / B + (1 : ℕ)) = (0 : ℕ) := _c0.t28
end OAI.Falconer.Regularization
namespace OAI.Falconer.Regularization
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem blockProduct_pos : ∀ {d : ℕ} (L : Finset (OAI.Falconer.Regularization.CellPath d)) (F : OAI.Falconer.Regularization.CellPath d → List ℕ) (N B i : ℕ) (p : OAI.Falconer.Regularization.CellPath d), (0 : ℕ) < OAI.Falconer.Regularization.blockProduct L F N B i p := _c0.t29
end OAI.Falconer.Regularization
namespace OAI.Falconer.Regularization
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem dyadic_radius_bracket : ∀ {m : ℕ} {r : ℝ}, (1 : ℝ) / (2 : ℝ) ^ m ≤ r → r ≤ (1 : ℝ) → ∃ j ≤ m, r ≤ (1 : ℝ) / (2 : ℝ) ^ j ∧ (1 : ℝ) / (2 : ℝ) ^ j ≤ (2 : ℝ) * r := _c0.t34
end OAI.Falconer.Regularization
namespace OAI.Falconer.Regularization
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem exists_large_planar_block_class :     ∀ {L : Finset (OAI.Falconer.Regularization.CellPath (2 : ℕ))} {N : ℕ},
      L ⊆ OAI.Falconer.cubePaths (2 : ℕ) N →
        L.Nonempty →
          ∀ (B K : ℕ),
            have F := OAI.Falconer.Regularization.blockLabel L N B (fun (x : OAI.Falconer.Regularization.CellPath (2 : ℕ)) => []) K;
            ∃ p ∈ L, L.card ≤ ((2 : ℕ) * B + (1 : ℕ)) ^ K * (OAI.Falconer.Regularization.classLeaves L F (F p)).card := _c0.t36
end OAI.Falconer.Regularization
namespace OAI.Falconer.Regularization
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem planarProfile_lipschitz : ∀ {N : ℕ}, (0 : ℕ) < N → ∀ {L : Finset (OAI.Falconer.Regularization.CellPath (2 : ℕ))}, L ⊆ OAI.Falconer.cubePaths (2 : ℕ) N → ∀ (F : OAI.Falconer.Regularization.CellPath (2 : ℕ) → List ℕ) (B K : ℕ) (p : OAI.Falconer.Regularization.CellPath (2 : ℕ)), LipschitzWith (2 : NNReal) fun (x : ℝ) => OAI.Falconer.Regularization.regularizedProfile L F N B K p ((↑N : ℝ) * x) := _c0.t40
end OAI.Falconer.Regularization
namespace OAI.Falconer.Regularization
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem prefixFiber_nonempty : ∀ {d : ℕ} {C : Finset (OAI.Falconer.Regularization.CellPath d)} {a : ℕ} {P : OAI.Falconer.Regularization.CellPath d}, P ∈ Finset.image (List.take a) C → (OAI.Falconer.Regularization.prefixFiber C a P).Nonempty := _c0.t41
end OAI.Falconer.Regularization
namespace OAI.Falconer.Regularization
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem prefixFiber_zero : ∀ {d : ℕ} (C : Finset (OAI.Falconer.Regularization.CellPath d)), OAI.Falconer.Regularization.prefixFiber C (0 : ℕ) [] = C := _c0.t42
end OAI.Falconer.Regularization
namespace OAI.Falconer.Regularization
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem regularizedProfile_lower_of_ratio_bound : ∀ {d N : ℕ}, (0 : ℕ) < N → ∀ {L : Finset (OAI.Falconer.Regularization.CellPath d)}, L ⊆ OAI.Falconer.cubePaths d N → ∀ (F : OAI.Falconer.Regularization.CellPath d → List ℕ) {B : ℕ}, (0 : ℕ) < B → ∀ (p : OAI.Falconer.Regularization.CellPath d) {i : ℕ}, i ≤ N / B + (1 : ℕ) → ∀ {t A : ℝ}, (↑(OAI.Falconer.Regularization.blockProduct L F N B i p) : ℝ) / (↑(OAI.Falconer.Regularization.blockProduct L F N B (N / B + (1 : ℕ)) p) : ℝ) ≤ (2 : ℝ) ^ (A - t * (↑(OAI.Falconer.Regularization.blockDepth N B i) : ℝ)) → t * (↑(OAI.Falconer.Regularization.blockDepth N B i) : ℝ) - A ≤ (↑N : ℝ) * OAI.Falconer.Regularization.regularizedProfile L F N B (N / B + (1 : ℕ)) p (↑(OAI.Falconer.Regularization.blockDepth N B i) : ℝ) := _c0.t50
end OAI.Falconer.Regularization
namespace OAI.Falconer.Regularization
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem regularizedProfile_zero : ∀ {d : ℕ} (L : Finset (OAI.Falconer.Regularization.CellPath d)) (F : OAI.Falconer.Regularization.CellPath d → List ℕ) (N B K : ℕ) (p : OAI.Falconer.Regularization.CellPath d), OAI.Falconer.Regularization.regularizedProfile L F N B K p (0 : ℝ) = (0 : ℝ) := _c0.t51
end OAI.Falconer.Regularization
namespace OAI.Falconer.Regularization
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem sourceClass_conditional_probability : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsProbabilityMeasure μ] (N B : ℕ) {p₀ : OAI.Falconer.Regularization.CellPath d}, p₀ ∈ OAI.Falconer.Regularization.regularizationLeaves Q μ N → ∀ (P : OAI.Falconer.Regularization.CellPath d), (0 : ENNReal) < (OAI.Falconer.Regularization.sourceClass Q μ N B p₀ : Set (OAI.Falconer.Space d) → ENNReal) (Q.descendant P).carrier → MeasureTheory.IsProbabilityMeasure (OAI.Falconer.Regularization.sourceClass Q μ N B p₀)[|(Q.descendant P).carrier] := _c0.t55
end OAI.Falconer.Regularization
namespace OAI.Falconer.Regularization
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem sourceClass_rescaled_dyadic_ball : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), Q.side = (1 : ℝ) → ∀ (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsProbabilityMeasure μ] {N B : ℕ}, (0 : ℕ) < N → (0 : ℕ) < B → ∀ {lam : ℝ}, (↑B : ℝ) ≤ lam * (↑N : ℝ) → (2 : ℝ) ^ (N / B + (2 : ℕ)) ≤ ((2 : ℝ) ^ N) ^ lam → ∀ {p₀ : OAI.Falconer.Regularization.CellPath d}, p₀ ∈ OAI.Falconer.Regularization.regularizationLeaves Q μ N → ∀ {p n : ℕ}, p ≤ n → n ≤ N → ∀ {P : OAI.Falconer.Regularization.CellPath d}, List.length P = p → (0 : ENNReal) < (OAI.Falconer.Regularization.sourceClass Q μ N B p₀ : Set (OAI.Falconer.Space d) → ENNReal) (Q.descendant P).carrier → ∀ (x : OAI.Falconer.Space d) {C : ℝ}, (0 : ℝ) ≤ C → ((MeasureTheory.Measure.map (OAI.Falconer.Regularization.cellScaleMap p (Q.descendant P).center) (OAI.Falconer.Regularization.sourceClass Q μ N B p₀)[|(Q.descendant P).carrier] : Set (OAI.Falconer.Space d) → ENNReal) (Metric.ball x (C / (2 : ℝ) ^ (n - p)))).toReal ≤ (↑(((2 : ℕ) * ⌈(2 : ℝ) * C + (4 : ℝ) * √(↑d : ℝ)⌉₊ + (1 : ℕ)) ^ d) : ℝ) * ((2 : ℝ) ^ N) ^ (OAI.Falconer.Regularization.sourceProfile Q μ N B p₀ (↑p : ℝ) - OAI.Falconer.Regularization.sourceProfile Q μ N B p₀ (↑n : ℝ) + (2 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * lam) := _c0.t58
end OAI.Falconer.Regularization
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem blockClass_parent_endpoint_ball :     ∀ {N a₀ : ℕ},
      (0 : ℕ) < N →
        ∀ {L L' : Finset (OAI.Falconer.Regularization.CellPath (2 : ℕ))},
          L ⊆ OAI.Falconer.cubePaths (2 : ℕ) N →
            L' ⊆ OAI.Falconer.cubePaths (2 : ℕ) N →
              ∀ (B : ℕ) (f g : OAI.Falconer.Regularization.CellPath (2 : ℕ) → List ℕ) (K : ℕ) (p q r₀ : OAI.Falconer.Regularization.CellPath (2 : ℕ)),
                OAI.Falconer.Regularization.classLeaves L' (OAI.Falconer.Regularization.blockLabel L' N B g K) (OAI.Falconer.Regularization.blockLabel L' N B g K q) ⊆ OAI.Falconer.Regularization.prefixFiber (OAI.Falconer.Regularization.classLeaves L (OAI.Falconer.Regularization.blockLabel L N B f K) (OAI.Falconer.Regularization.blockLabel L N B f K p)) a₀ r₀ →
                  ∀ {M : ℝ},
                    (0 : ℝ) ≤ M →
                      (↑(OAI.Falconer.Regularization.prefixFiber (OAI.Falconer.Regularization.classLeaves L (OAI.Falconer.Regularization.blockLabel L N B f K) (OAI.Falconer.Regularization.blockLabel L N B f K p)) a₀ r₀).card : ℝ) ≤ M * (↑(OAI.Falconer.Regularization.classLeaves L' (OAI.Falconer.Regularization.blockLabel L' N B g K) (OAI.Falconer.Regularization.blockLabel L' N B g K q)).card : ℝ) →
                        ∀ (Q : OAI.Falconer.DyadicCube (2 : ℕ)),
                          Q.side = (1 : ℝ) →
                            ∀ {i j : ℕ},
                              j ≤ i →
                                i ≤ K →
                                  a₀ ≤ OAI.Falconer.Regularization.blockDepth N B i →
                                    ∀ {p₀ : OAI.Falconer.Regularization.CellPath (2 : ℕ)},
                                      p₀ ∈ Finset.image (List.take (OAI.Falconer.Regularization.blockDepth N B i)) (OAI.Falconer.Regularization.classLeaves L' (OAI.Falconer.Regularization.blockLabel L' N B g K) (OAI.Falconer.Regularization.blockLabel L' N B g K q)) →
                                        ∀ {s A : ℝ},
                                          (0 : ℝ) ≤ s →
                                            (0 : ℝ) ≤ A →
                                              (∀ (k : ℕ),
                                                  j ≤ k →
                                                    k ≤ i →
                                                      have F := OAI.Falconer.Regularization.blockLabel L N B f K;
                                                      s * ((↑(OAI.Falconer.Regularization.blockDepth N B k) : ℝ) - (↑(OAI.Falconer.Regularization.blockDepth N B i) : ℝ)) - A ≤ (↑N : ℝ) * (OAI.Falconer.Regularization.regularizedProfile L F N B K p (↑(OAI.Falconer.Regularization.blockDepth N B k) : ℝ) - OAI.Falconer.Regularization.regularizedProfile L F N B K p (↑(OAI.Falconer.Regularization.blockDepth N B i) : ℝ))) →
                                                have S := OAI.Falconer.Regularization.classLeaves L' (OAI.Falconer.Regularization.blockLabel L' N B g K) (OAI.Falconer.Regularization.blockLabel L' N B g K q);
                                                have C := (49 : ℝ) * ((2 : ℝ) ^ (i + j) * (2 : ℝ) ^ A * ((2 : ℝ) ^ B) ^ s) * (4 : ℝ) ^ s * (M * (2 : ℝ) ^ ((2 : ℕ) * i + (2 : ℕ) * j));
                                                have Z := OAI.Falconer.blockEndpointSet Q S (OAI.Falconer.Regularization.blockDepth N B i) (OAI.Falconer.Regularization.blockDepth N B j) p₀;
                                                Z.Nonempty ∧ OAI.Falconer.InBoundedLineChart Z ∧ OAI.Falconer.FiniteSeparatedAt ((1 : ℝ) / (2 : ℝ) ^ (OAI.Falconer.Regularization.blockDepth N B j - OAI.Falconer.Regularization.blockDepth N B i)) Z ∧ OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ (OAI.Falconer.Regularization.blockDepth N B j - OAI.Falconer.Regularization.blockDepth N B i)) s C Z ∧ OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ (OAI.Falconer.Regularization.blockDepth N B j - OAI.Falconer.Regularization.blockDepth N B i + (2 : ℕ))) s (Max.max (1 : ℝ) C * (4 : ℝ) ^ s) (OAI.Falconer.quarterEndpointSet Q S (OAI.Falconer.Regularization.blockDepth N B i) (OAI.Falconer.Regularization.blockDepth N B j) p₀) := _c0.t64
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem blockClass_parent_refine_quarter_endpoint_subset :     ∀ {N a₀ : ℕ} {L L' : Finset (OAI.Falconer.Regularization.CellPath (2 : ℕ))},
      L ⊆ OAI.Falconer.cubePaths (2 : ℕ) N →
        L' ⊆ OAI.Falconer.cubePaths (2 : ℕ) N →
          ∀ (B : ℕ) (f g : OAI.Falconer.Regularization.CellPath (2 : ℕ) → List ℕ) (K : ℕ) (p q r₀ : OAI.Falconer.Regularization.CellPath (2 : ℕ)),
            OAI.Falconer.Regularization.classLeaves L' (OAI.Falconer.Regularization.blockLabel L' N B g K) (OAI.Falconer.Regularization.blockLabel L' N B g K q) ⊆ OAI.Falconer.Regularization.prefixFiber (OAI.Falconer.Regularization.classLeaves L (OAI.Falconer.Regularization.blockLabel L N B f K) (OAI.Falconer.Regularization.blockLabel L N B f K p)) a₀ r₀ →
              ∀ {M : ℝ},
                (0 : ℝ) ≤ M →
                  (↑(OAI.Falconer.Regularization.prefixFiber (OAI.Falconer.Regularization.classLeaves L (OAI.Falconer.Regularization.blockLabel L N B f K) (OAI.Falconer.Regularization.blockLabel L N B f K p)) a₀ r₀).card : ℝ) ≤ M * (↑(OAI.Falconer.Regularization.classLeaves L' (OAI.Falconer.Regularization.blockLabel L' N B g K) (OAI.Falconer.Regularization.blockLabel L' N B g K q)).card : ℝ) →
                    ∀ (Q : OAI.Falconer.DyadicCube (2 : ℕ)),
                      Q.side = (1 : ℝ) →
                        ∀ {i j : ℕ},
                          j ≤ i →
                            i ≤ K →
                              a₀ ≤ OAI.Falconer.Regularization.blockDepth N B i →
                                ∀ p₀ ∈ Finset.image (List.take (OAI.Falconer.Regularization.blockDepth N B i)) (OAI.Falconer.Regularization.classLeaves L' (OAI.Falconer.Regularization.blockLabel L' N B g K) (OAI.Falconer.Regularization.blockLabel L' N B g K q)),
                                  ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))),
                                    P.Nonempty →
                                      P ⊆ OAI.Falconer.quarterEndpointSet Q (OAI.Falconer.Regularization.classLeaves L' (OAI.Falconer.Regularization.blockLabel L' N B g K) (OAI.Falconer.Regularization.blockLabel L' N B g K q)) (OAI.Falconer.Regularization.blockDepth N B i) (OAI.Falconer.Regularization.blockDepth N B j) p₀ →
                                        ∀ {H : ℝ},
                                          (0 : ℝ) ≤ H →
                                            (↑(OAI.Falconer.quarterEndpointSet Q (OAI.Falconer.Regularization.classLeaves L' (OAI.Falconer.Regularization.blockLabel L' N B g K) (OAI.Falconer.Regularization.blockLabel L' N B g K q)) (OAI.Falconer.Regularization.blockDepth N B i) (OAI.Falconer.Regularization.blockDepth N B j) p₀).card : ℝ) ≤ H * (↑P.card : ℝ) →
                                              have C := OAI.Falconer.Regularization.classLeaves L (OAI.Falconer.Regularization.blockLabel L N B f K) (OAI.Falconer.Regularization.blockLabel L N B f K p);
                                              have S := OAI.Falconer.Regularization.classLeaves L' (OAI.Falconer.Regularization.blockLabel L' N B g K) (OAI.Falconer.Regularization.blockLabel L' N B g K q);
                                              have M' := M * (2 : ℝ) ^ ((2 : ℕ) * i) * (H * (2 : ℝ) ^ j * (↑((2 : ℕ) * B + (1 : ℕ)) : ℝ) ^ K);
                                              ∃ E ⊆ OAI.Falconer.Regularization.prefixFiber S (OAI.Falconer.Regularization.blockDepth N B i) p₀,
                                                E ⊆ OAI.Falconer.cubePaths (2 : ℕ) N ∧
                                                  E ⊆ OAI.Falconer.Regularization.prefixFiber C (OAI.Falconer.Regularization.blockDepth N B i) p₀ ∧
                                                    ∃ u ∈ E,
                                                      have T := OAI.Falconer.Regularization.classLeaves E (OAI.Falconer.Regularization.blockLabel E N B (fun (x : OAI.Falconer.Regularization.CellPath (2 : ℕ)) => []) K) (OAI.Falconer.Regularization.blockLabel E N B (fun (x : OAI.Falconer.Regularization.CellPath (2 : ℕ)) => []) K u);
                                                      T ⊆ E ∧ T.Nonempty ∧ (↑(OAI.Falconer.Regularization.prefixFiber C (OAI.Falconer.Regularization.blockDepth N B i) p₀).card : ℝ) ≤ M' * (↑T.card : ℝ) ∧ OAI.Falconer.quarterEndpointSet Q T (OAI.Falconer.Regularization.blockDepth N B i) (OAI.Falconer.Regularization.blockDepth N B j) p₀ ⊆ P := _c0.t65
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem blockClass_retained_midscale_cover :     ∀ {N : ℕ},
      (0 : ℕ) < N →
        ∀ {L L' : Finset (OAI.Falconer.Regularization.CellPath (2 : ℕ))},
          L ⊆ OAI.Falconer.cubePaths (2 : ℕ) N →
            ∀ (B : ℕ) (f g : OAI.Falconer.Regularization.CellPath (2 : ℕ) → List ℕ) (K : ℕ) (p q : OAI.Falconer.Regularization.CellPath (2 : ℕ)),
              OAI.Falconer.Regularization.classLeaves L' (OAI.Falconer.Regularization.blockLabel L' N B g K) (OAI.Falconer.Regularization.blockLabel L' N B g K q) ⊆ OAI.Falconer.Regularization.classLeaves L (OAI.Falconer.Regularization.blockLabel L N B f K) (OAI.Falconer.Regularization.blockLabel L N B f K p) →
                ∀ (Q : OAI.Falconer.DyadicCube (2 : ℕ)),
                  Q.side = (1 : ℝ) →
                    ∀ {i j : ℕ},
                      j ≤ i →
                        i ≤ K →
                          ∀ {p₀ : OAI.Falconer.Regularization.CellPath (2 : ℕ)},
                            p₀ ∈ Finset.image (List.take (OAI.Falconer.Regularization.blockDepth N B i)) (OAI.Falconer.Regularization.classLeaves L' (OAI.Falconer.Regularization.blockLabel L' N B g K) (OAI.Falconer.Regularization.blockLabel L' N B g K q)) →
                              ∀ {n : ℕ},
                                (3 : ℕ) ≤ n →
                                  OAI.Falconer.Regularization.blockDepth N B j - OAI.Falconer.Regularization.blockDepth N B i = (2 : ℕ) * n →
                                    ∀ {t A : ℝ},
                                      (0 : ℝ) ≤ t →
                                        (∀ (k : ℕ),
                                            j ≤ k →
                                              k ≤ i →
                                                have F := OAI.Falconer.Regularization.blockLabel L N B f K;
                                                (↑N : ℝ) * (OAI.Falconer.Regularization.regularizedProfile L F N B K p (↑(OAI.Falconer.Regularization.blockDepth N B k) : ℝ) - OAI.Falconer.Regularization.regularizedProfile L F N B K p (↑(OAI.Falconer.Regularization.blockDepth N B i) : ℝ)) ≤ t * ((↑(OAI.Falconer.Regularization.blockDepth N B k) : ℝ) - (↑(OAI.Falconer.Regularization.blockDepth N B i) : ℝ)) + A) →
                                          have S := OAI.Falconer.Regularization.classLeaves L' (OAI.Falconer.Regularization.blockLabel L' N B g K) (OAI.Falconer.Regularization.blockLabel L' N B g K q);
                                          have Z := OAI.Falconer.blockEndpointSet Q S (OAI.Falconer.Regularization.blockDepth N B i) (OAI.Falconer.Regularization.blockDepth N B j) p₀;
                                          (↑(Finset.image (OAI.Falconer.coarsePlanarRound ((1 : ℝ) / (2 : ℝ) ^ (n + (3 : ℕ)))) Z).card : ℝ) ≤ (49 : ℝ) * ((2 : ℝ) ^ i * (2 : ℝ) ^ (t * ((↑B : ℝ) + (3 : ℝ)) + A)) / ((1 : ℝ) / (2 : ℝ) ^ n) ^ t := _c0.t66
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem centered_packet_product_power :     ∀ {κ : ℝ},
      (0 : ℝ) < κ →
        κ ≤ (1 : ℝ) →
          ∃ (ε : ℝ) (η : ℝ) (N0 : ℕ),
            (0 : ℝ) < ε ∧
              (0 : ℝ) < η ∧
                (0 : ℕ) < N0 ∧
                  ∀ (N : ℕ),
                    N0 ≤ N →
                      have Δ := (4 : ℝ) * (1 / 2 : ℝ) ^ N;
                      have D := Real.exp (ε * (↑N : ℝ) * Real.log (2 : ℝ));
                      ∀ (s c b : ℝ) (Y : Finset ℝ) (P : ℝ → Finset (OAI.Falconer.Space (2 : ℕ))) (S : Finset (OAI.Falconer.Space (2 : ℕ))) (T : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))) (NP : ℕ),
                        have L := Real.exp ((s - ε) * (↑N : ℝ) * Real.log (2 : ℝ));
                        have U := Real.exp ((s + ε) * (↑N : ℝ) * Real.log (2 : ℝ));
                        κ ≤ s → s ≤ (1 : ℝ) - (8 : ℝ) * κ → Y.Nonempty → (0 : ℕ) < NP → (↑NP : ℝ) ≤ U → (∀ y ∈ Y, |y| ≤ (1 : ℝ) ∧ OAI.Falconer.FiniteSeparatedAt Δ (P y) ∧ OAI.Falconer.NormalizedFiniteBallBound Δ s D (P y) ∧ L ≤ (↑(P y).card : ℝ) ∧ (P y).card ≤ NP ∧ ∀ x ∈ P y, x.ofLp (0 : Fin (2 : ℕ)) = y) → (∀ y ∈ Y, ∀ x ∈ P y, ∃ p ∈ S, p.ofLp (1 : Fin (2 : ℕ)) + c * p.ofLp (0 : Fin (2 : ℕ)) - b = Δ * x.ofLp (1 : Fin (2 : ℕ)) ∧ |p.ofLp (0 : Fin (2 : ℕ)) - y| ≤ Δ) → (∀ p ∈ S, OAI.Falconer.FiniteSeparatedAt (Δ ^ (2 : ℕ)) (T p) ∧ OAI.Falconer.NormalizedFiniteBallBound (Δ ^ (2 : ℕ)) s (D / Δ ^ s) (T p) ∧ L ≤ (↑(T p).card : ℝ) ∧ (↑(T p).card : ℝ) ≤ U ∧ ∀ l ∈ T p, |l.ofLp (0 : Fin (2 : ℕ))| ≤ (1 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ |l.ofLp (0 : Fin (2 : ℕ)) + c| ≤ Δ ∧ |l.ofLp (1 : Fin (2 : ℕ)) - b| ≤ Δ ∧ OAI.Falconer.TubeIncident (Δ ^ (2 : ℕ)) p l) → (∀ (u r : ℝ), (1 / 2 : ℝ) ^ N ≤ r → r ≤ (1 : ℝ) → OAI.Falconer.scalarBallMass Y u r ≤ D * r ^ ((2 : ℝ) * κ) * (↑Y.card : ℝ)) → Real.exp (((2 : ℝ) * s + η) * (↑N : ℝ) * Real.log (2 : ℝ)) ≤ (↑(S.biUnion T).card : ℝ) := _c0.t68
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem coarsePlanarRound_near : ∀ {Δ : ℝ}, (0 : ℝ) < Δ → ∀ (p : OAI.Falconer.Space (2 : ℕ)), Dist.dist p (OAI.Falconer.coarsePlanarRound Δ p) ≤ Δ := _c0.t69
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem coarsePlanarRound_separated : ∀ {Δ : ℝ}, (0 : ℝ) < Δ → ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))), OAI.Falconer.FiniteSeparatedAt Δ (Finset.image (OAI.Falconer.coarsePlanarRound Δ) P) := _c0.t70
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem comparable_pencil_size_upper : ∀ (N : ℕ) {s t K m L : ℝ}, (0 : ℝ) ≤ s → s < t → (1 : ℝ) ≤ K → (0 : ℝ) < m → (0 : ℝ) ≤ L → ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))) (T : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), P.Nonempty → OAI.Falconer.InBoundedLineChart P → OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ N) t K P → (∀ x ∈ P, m ≤ (↑(T x).card : ℝ) ∧ (↑(T x).card : ℝ) ≤ (2 : ℝ) * m ∧ OAI.Falconer.InBoundedLineChart (T x) ∧ OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ N) s K (T x) ∧ ∀ l ∈ T x, OAI.Falconer.TubeIncident ((1 : ℝ) / (2 : ℝ) ^ N) x l) → (↑(P.biUnion T).card : ℝ) ≤ L → m ≤ (2 : ℝ) * L * K * ((80 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ N)) ^ s * ((1 : ℝ) + K * OAI.Falconer.planarPotentialConstant s t) := _c0.t71
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem dyadic_inverse_power_eq : ∀ (n : ℕ) (s : ℝ), ((1 : ℝ) / (2 : ℝ) ^ n) ^ s = (2 : ℝ) ^ (-s * (↑n : ℝ)) := _c0.t75
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem exists_planar_leaf_injection : ∀ {δ : ℝ} {P : Finset (OAI.Falconer.Space (2 : ℕ))}, OAI.Falconer.FiniteSeparatedAt δ P → ∀ (Q : OAI.Falconer.DyadicCube (2 : ℕ)), (0 : ℝ) < Q.side → (∀ x ∈ P, x ∈ Q.carrier) → ∀ (N : ℕ), √(2 : ℝ) * (Q.side / (2 : ℝ) ^ N) < δ → ∃ (l : OAI.Falconer.Space (2 : ℕ) → OAI.Falconer.Regularization.CellPath (2 : ℕ)), (∀ x ∈ P, l x ∈ OAI.Falconer.cubePaths (2 : ℕ) N ∧ x ∈ (Q.descendant (l x)).carrier) ∧ Set.InjOn l (↑P : Set (OAI.Falconer.Space (2 : ℕ))) := _c0.t77
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem exists_separated_cover : ∀ (S : Finset (OAI.Falconer.Space (2 : ℕ))) {δ : ℝ}, (0 : ℝ) ≤ δ → ∃ P ⊆ S, OAI.Falconer.FiniteSeparatedAt δ P ∧ ∀ x ∈ S, ∃ y ∈ P, Dist.dist x y ≤ δ := _c0.t78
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
theorem frozen_coarse_configuration :     ∀ {δ s t K m M : ℝ},
      (0 : ℝ) < δ →
        (0 : ℝ) ≤ K →
          (0 : ℝ) < m →
            (0 : ℝ) < M →
              ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))) (T G : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))),
                P.Nonempty →
                  OAI.Falconer.NormalizedFiniteBallBound δ t K P →
                    (∀ x ∈ P, m ≤ (↑(T x).card : ℝ) ∧ (↑(T x).card : ℝ) ≤ M ∧ OAI.Falconer.InBoundedLineChart (T x) ∧ OAI.Falconer.FiniteSeparatedAt δ (T x) ∧ OAI.Falconer.NormalizedFiniteBallBound δ s K (T x) ∧ ∀ l ∈ T x, OAI.Falconer.TubeIncident δ x l) →
                      ∀ (D : ℕ),
                        (∀ a ∈ P.biUnion T, (G a).Nonempty ∧ (G a).card ≤ D) →
                          have J := Nat.log (2 : ℕ) D + (1 : ℕ);
                          have F := (2 : ℝ) * (↑J : ℝ) * M / m;
                          ∃ R ⊆ P, R.Nonempty ∧ (↑P.card : ℝ) ≤ F * (↑R.card : ℝ) ∧ OAI.Falconer.NormalizedFiniteBallBound δ t (K * F) R ∧ ∃ (U : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), (∀ x ∈ R, U x ⊆ T x ∧ (U x).Nonempty ∧ m / ((2 : ℝ) * (↑J : ℝ)) ≤ (↑(U x).card : ℝ) ∧ (↑(U x).card : ℝ) ≤ M ∧ OAI.Falconer.InBoundedLineChart (U x) ∧ OAI.Falconer.FiniteSeparatedAt δ (U x) ∧ OAI.Falconer.NormalizedFiniteBallBound δ s (K * F) (U x) ∧ ∀ l ∈ U x, OAI.Falconer.TubeIncident δ x l) ∧ R.biUnion U ⊆ P.biUnion T ∧ ∑ a ∈ R.biUnion U, (↑(G a).card : ℝ) ≤ ∑ a ∈ P.biUnion T, (↑(G a).card : ℝ) ∧ ∃ (k : ℕ), ∀ a ∈ R.biUnion U, (2 : ℕ) ^ k ≤ (G a).card ∧ (G a).card < (2 : ℕ) ^ (k + (1 : ℕ)) := _c0.t81
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem good_coarse_rows : ∀ (N : ℕ) {s t K KP m M L R τ : ℝ}, (0 : ℝ) ≤ s → s < t → τ ≤ (1 : ℝ) → τ ≤ t - s → (1 : ℝ) ≤ K → (1 : ℝ) ≤ KP → (0 : ℝ) < m → (0 : ℝ) < L → (1 : ℝ) ≤ R → ∀ (C : Finset (OAI.Falconer.Space (2 : ℕ))) (T Q : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), C.Nonempty → OAI.Falconer.InBoundedLineChart C → OAI.Falconer.FiniteSeparatedAt ((1 : ℝ) / (2 : ℝ) ^ (N + (3 : ℕ))) C → OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ (N + (3 : ℕ))) t K C → (∀ x ∈ C, m ≤ (↑(T x).card : ℝ) ∧ (↑(T x).card : ℝ) ≤ M ∧ OAI.Falconer.InBoundedLineChart (T x) ∧ OAI.Falconer.FiniteSeparatedAt ((1 : ℝ) / (2 : ℝ) ^ (N + (3 : ℕ))) (T x) ∧ OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ (N + (3 : ℕ))) s K (T x) ∧ ∀ l ∈ T x, OAI.Falconer.TubeIncident ((1 : ℝ) / (2 : ℝ) ^ (N + (3 : ℕ))) x l) → (∀ x ∈ C, (Q x).Nonempty ∧ OAI.Falconer.InBoundedLineChart (Q x) ∧ OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ N) t KP (Q x)) → (↑(C.biUnion T).card : ℝ) ≤ L → (4 : ℝ) * OAI.Falconer.pencilEnergyCutoff (N + (3 : ℕ)) s t ((50 : ℝ) * K) M (m / (50 : ℝ)) C * ((4 : ℝ) * L / (m / (50 : ℝ) * (↑C.card : ℝ))) ^ (2 : ℕ) * (2 : ℝ) ^ (t - s) ≤ R → ∃ l ∈ C.biUnion T, ∃ (Y : Finset ℝ), Y.Nonempty ∧ m * (↑C.card : ℝ) / ((10000 : ℝ) * L) ≤ (↑Y.card : ℝ) ∧ (∀ (u r : ℝ), (1 : ℝ) / (2 : ℝ) ^ (N + (3 : ℕ)) ≤ r → r ≤ (1 : ℝ) → OAI.Falconer.scalarBallMass Y u r ≤ (100 : ℝ) * R * r ^ τ * (↑Y.card : ℝ)) ∧ ∃ (c : ℝ → OAI.Falconer.Space (2 : ℕ)), ∀ y ∈ Y, c y ∈ C ∧ (c y).ofLp (0 : Fin (2 : ℕ)) = y ∧ |y| ≤ (1 : ℝ) ∧ l ∈ T (c y) ∧ OAI.Falconer.planarProjectionEnergy N s (-l.ofLp (0 : Fin (2 : ℕ))) (Q (c y)) ≤ (2 : ℝ) * OAI.Falconer.projectionEnergyBudget N s t ((25 : ℝ) * K * (4 : ℝ) ^ s) KP * (↑(Q (c y)).card : ℝ) ^ (2 : ℕ) := _c0.t82
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem intervalSecantError_abs_sub_le : ∀ {f : ℝ → ℝ}, LipschitzWith (2 : NNReal) f → ∀ (a : ℝ) {h : ℝ}, (0 : ℝ) < h → ∀ (x y : ℝ), |OAI.Falconer.intervalSecantError f a h x - OAI.Falconer.intervalSecantError f a h y| ≤ (4 : ℝ) * |x - y| := _c0.t87
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem intervalSecantSlope_abs_le : ∀ {f : ℝ → ℝ}, LipschitzWith (2 : NNReal) f → ∀ (a : ℝ) {h : ℝ}, (0 : ℝ) < h → |OAI.Falconer.intervalSecantSlope f a h| ≤ (2 : ℝ) := _c0.t88
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem leaf_image_prefix_count_bound : ∀ {δ s K r : ℝ}, (0 : ℝ) < δ → (0 : ℝ) ≤ K → ∀ {P : Finset (OAI.Falconer.Space (2 : ℕ))}, OAI.Falconer.NormalizedFiniteBallBound δ s K P → ∀ (Q : OAI.Falconer.DyadicCube (2 : ℕ)), (0 : ℝ) < Q.side → ∀ {N k : ℕ}, k ≤ N → ∀ {l : OAI.Falconer.Space (2 : ℕ) → OAI.Falconer.Regularization.CellPath (2 : ℕ)}, Set.InjOn l (↑P : Set (OAI.Falconer.Space (2 : ℕ))) → (∀ x ∈ P, l x ∈ OAI.Falconer.cubePaths (2 : ℕ) N ∧ x ∈ (Q.descendant (l x)).carrier) → δ ≤ r → r ≤ (1 : ℝ) → √(2 : ℝ) * (Q.side / (2 : ℝ) ^ k) ≤ r → ∀ (p : OAI.Falconer.Regularization.CellPath (2 : ℕ)), (↑(OAI.Falconer.Regularization.prefixFiber (Finset.image l P) k p).card : ℝ) ≤ K * r ^ s * (↑(Finset.image l P).card : ℝ) := _c0.t89
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem localCellLine_incident : ∀ {δ Δ : ℝ}, (0 : ℝ) < Δ → ∀ (y a : ℝ) (p l : OAI.Falconer.Space (2 : ℕ)), OAI.Falconer.TubeIncident δ p l → OAI.Falconer.TubeIncident (δ / Δ) (OAI.Falconer.localPacketPoint Δ y a p) (OAI.Falconer.localCellLine Δ y a l) := _c0.t90
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem localCellLine_injective : ∀ {Δ : ℝ}, (0 : ℝ) < Δ → ∀ (y a : ℝ), Function.Injective (OAI.Falconer.localCellLine Δ y a) := _c0.t91
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem localCellLine_leftInverse : ∀ {Δ : ℝ}, (0 : ℝ) < Δ → ∀ (y a : ℝ), Function.LeftInverse (OAI.Falconer.unlocalCellLine Δ y a) (OAI.Falconer.localCellLine Δ y a) := _c0.t92
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem localPacketPoint_chart : ∀ {Δ y a : ℝ}, (0 : ℝ) < Δ → ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))), (∀ p ∈ P, |p.ofLp (0 : Fin (2 : ℕ)) - y| ≤ Δ ∧ |p.ofLp (1 : Fin (2 : ℕ)) - a| ≤ Δ) → OAI.Falconer.InBoundedLineChart (Finset.image (OAI.Falconer.localPacketPoint Δ y a) P) := _c0.t93
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem localPacketPoint_injective : ∀ {Δ : ℝ}, (0 : ℝ) < Δ → ∀ (y a : ℝ), Function.Injective (OAI.Falconer.localPacketPoint Δ y a) := _c0.t94
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem longitudinal_test_error : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {w z : E}, ‖w‖ = (1 : ℝ) → ∀ (u v : E), |Inner.inner ℝ w u - Inner.inner ℝ z v| ≤ ‖u - v‖ + ‖w - z‖ * ‖v‖ := _c0.t95
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem normalizedFiniteBallBound_mono_constant : ∀ {δ s A B : ℝ} {P : Finset (OAI.Falconer.Space (2 : ℕ))}, (0 : ℝ) ≤ δ → A ≤ B → OAI.Falconer.NormalizedFiniteBallBound δ s A P → OAI.Falconer.NormalizedFiniteBallBound δ s B P := _c0.t98
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem normalized_ball_bound_all_radii : ∀ {δ t K : ℝ} {G : Finset (OAI.Falconer.Space (2 : ℕ))}, (0 : ℝ) ≤ t → (1 : ℝ) ≤ K → OAI.Falconer.NormalizedFiniteBallBound δ t K G → ∀ (z : OAI.Falconer.Space (2 : ℕ)) (r : ℝ), δ ≤ r → (↑{p ∈ G | Dist.dist p z ≤ r}.card : ℝ) ≤ K * r ^ t * (↑G.card : ℝ) := _c0.t99
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem normalized_finite_ball_bound_subset : ∀ {δ s K C : ℝ} {P S : Finset (OAI.Falconer.Space (2 : ℕ))}, (0 : ℝ) ≤ δ → (0 : ℝ) ≤ K → S ⊆ P → (↑P.card : ℝ) ≤ C * (↑S.card : ℝ) → OAI.Falconer.NormalizedFiniteBallBound δ s K P → OAI.Falconer.NormalizedFiniteBallBound δ s (K * C) S := _c0.t100
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem packet_size_from_variable_incidence : ∀ (N : ℕ) {s t K m M n B : ℝ}, (0 : ℝ) ≤ s → s < t → (1 : ℝ) ≤ K → (0 : ℝ) ≤ m → (0 : ℝ) ≤ M → (0 : ℝ) ≤ n → ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))) (T : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), P.Nonempty → OAI.Falconer.InBoundedLineChart P → OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ N) t K P → (∀ x ∈ P, m ≤ (↑(T x).card : ℝ) ∧ (↑(T x).card : ℝ) ≤ M ∧ OAI.Falconer.InBoundedLineChart (T x) ∧ OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ N) s K (T x) ∧ ∀ l ∈ T x, OAI.Falconer.TubeIncident ((1 : ℝ) / (2 : ℝ) ^ N) x l) → ∀ (b : OAI.Falconer.Space (2 : ℕ) → ℕ), (∀ l ∈ P.biUnion T, n ≤ (↑(b l) : ℝ)) → ∑ l ∈ P.biUnion T, (↑(b l) : ℝ) ≤ B → n * m ^ (2 : ℕ) ≤ B * (K * ((80 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ N)) ^ s * M * ((1 : ℝ) + K * OAI.Falconer.planarPotentialConstant s t)) := _c0.t101
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem perpendicularPart_test_error : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {w z : E}, ‖w‖ = (1 : ℝ) → ‖z‖ = (1 : ℝ) → ∀ (u v : E), ‖OAI.Falconer.perpendicularPart w u - OAI.Falconer.perpendicularPart z v‖ ≤ ‖u - v‖ + (2 : ℝ) * ‖w - z‖ * ‖v‖ := _c0.t105
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem planarPotentialConstant_gap : ∀ {κ s t : ℝ}, (0 : ℝ) < κ → s ≤ (1 : ℝ) → κ ≤ t - s → OAI.Falconer.planarPotentialConstant s t ≤ OAI.Falconer.projectionGapConstant κ := _c0.t106
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem planarPotentialConstant_pos : ∀ {b f : ℝ}, b < f → (0 : ℝ) < OAI.Falconer.planarPotentialConstant b f := _c0.t107
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem planarQuarter_apply : ∀ (p : OAI.Falconer.Space (2 : ℕ)) (i : Fin (2 : ℕ)), (OAI.Falconer.planarQuarter p).ofLp i = p.ofLp i / (4 : (fun (x : Fin (2 : ℕ)) => ℝ) i) := _c0.t108
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem planarQuarter_dist : ∀ (p q : OAI.Falconer.Space (2 : ℕ)), Dist.dist (OAI.Falconer.planarQuarter p) (OAI.Falconer.planarQuarter q) = Dist.dist p q / (4 : ℝ) := _c0.t109
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem planarQuarter_regular : ∀ {δ t K : ℝ}, (0 : ℝ) < δ → (0 : ℝ) ≤ t → (1 : ℝ) ≤ K → ∀ (G : Finset (OAI.Falconer.Space (2 : ℕ))), OAI.Falconer.NormalizedFiniteBallBound δ t K G → OAI.Falconer.NormalizedFiniteBallBound (δ / (4 : ℝ)) t (K * (4 : ℝ) ^ t) (Finset.image OAI.Falconer.planarQuarter G) := _c0.t110
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem planarQuarter_separated : ∀ {δ : ℝ} (G : Finset (OAI.Falconer.Space (2 : ℕ))), OAI.Falconer.FiniteSeparatedAt δ G → OAI.Falconer.FiniteSeparatedAt (δ / (4 : ℝ)) (Finset.image OAI.Falconer.planarQuarter G) := _c0.t111
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem planar_critical_normalized_ratio : ∀ (N : ℕ) {s K m R : ℝ}, (0 : ℝ) ≤ s → (1 : ℝ) ≤ K → (0 : ℝ) < m → ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))) (T : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), P.Nonempty → OAI.Falconer.InBoundedLineChart P → OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ N) s K P → (∀ x ∈ P, m ≤ (↑(T x).card : ℝ) ∧ (↑(T x).card : ℝ) ≤ R * m ∧ OAI.Falconer.InBoundedLineChart (T x) ∧ OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ N) s K (T x) ∧ ∀ l ∈ T x, OAI.Falconer.TubeIncident ((1 : ℝ) / (2 : ℝ) ^ N) x l) → ((1 : ℝ) / (2 : ℝ) ^ N) ^ (-s) ≤ R * K * (80 : ℝ) ^ s * ((1 : ℝ) + K * OAI.Falconer.planarCriticalConstant N s) * ((↑(P.biUnion T).card : ℝ) / m) := _c0.t112
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem planar_dist_le_coordinate_sum : ∀ (x y : OAI.Falconer.Space (2 : ℕ)), Dist.dist x y ≤ |x.ofLp (0 : Fin (2 : ℕ)) - y.ofLp (0 : Fin (2 : ℕ))| + |x.ofLp (1 : Fin (2 : ℕ)) - y.ofLp (1 : Fin (2 : ℕ))| := _c0.t113
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem planar_interpolated_incidence : ∀ (N : ℕ) {s t u θ K m M : ℝ}, (0 : ℝ) ≤ s → (0 : ℝ) ≤ u → u < t → (1 : ℝ) ≤ K → (0 : ℝ) ≤ m → (0 : ℝ) < θ → θ < (1 : ℝ) → s * θ + (2 : ℝ) * ((1 : ℝ) - θ) = u → ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))) (T : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), P.Nonempty → OAI.Falconer.InBoundedLineChart P → OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ N) t K P → (∀ x ∈ P, m ≤ (↑(T x).card : ℝ) ∧ (↑(T x).card : ℝ) ≤ M ∧ OAI.Falconer.InBoundedLineChart (T x) ∧ OAI.Falconer.FiniteSeparatedAt ((1 : ℝ) / (2 : ℝ) ^ N) (T x) ∧ OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ N) s K (T x) ∧ ∀ l ∈ T x, OAI.Falconer.TubeIncident ((1 : ℝ) / (2 : ℝ) ^ N) x l) → m ^ (2 : ℕ) ≤ (↑(P.biUnion T).card : ℝ) * ((K * ((80 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ N)) ^ s * M) ^ θ * (25921 : ℝ) ^ ((1 : ℝ) - θ) * ((1 : ℝ) + K * OAI.Falconer.planarPotentialConstant u t)) := _c0.t114
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem projectedSubsetSampleConstant_upper : ∀ (N : ℕ) {s t KI KP ρ D H : ℝ}, s < t → s ≤ (1 : ℝ) → (0 : ℝ) ≤ KI → (0 : ℝ) ≤ KP → (1 : ℝ) ≤ D → KI ≤ D → KP ≤ D → (0 : ℝ) < ρ → (1 : ℝ) / D ≤ ρ → (0 : ℝ) ≤ H → OAI.Falconer.planarPotentialConstant s t ≤ H → OAI.Falconer.projectedSubsetSampleConstant N s t KI KP ρ ≤ (512 : ℝ) * ((64 : ℝ) * Real.exp (1 : ℝ) * ((1 : ℝ) + (32 : ℝ) * H) + (100 : ℝ)) ^ (2 : ℕ) * ((↑N : ℝ) + (1 : ℝ)) ^ (2 : ℕ) * D ^ (8 : ℕ) := _c0.t118
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem projected_packet_row : ∀ {Δ y a s K : ℝ}, (0 : ℝ) < Δ → ∀ (S Q : Finset (OAI.Falconer.Space (2 : ℕ))), Q.Nonempty → Q ⊆ Finset.image (fun (p : OAI.Falconer.Space (2 : ℕ)) => OAI.Falconer.rowPoint (0 : ℝ) ((p.ofLp (1 : Fin (2 : ℕ)) - a) / ((4 : ℝ) * Δ))) S → (∀ p ∈ S, |p.ofLp (0 : Fin (2 : ℕ)) - y| ≤ Δ) → OAI.Falconer.FiniteSeparatedAt (Δ / (4 : ℝ)) Q → OAI.Falconer.NormalizedFiniteBallBound (Δ / (4 : ℝ)) s K Q → ∃ (R : Finset (OAI.Falconer.Space (2 : ℕ))), R.Nonempty ∧ R.card = Q.card ∧ OAI.Falconer.FiniteSeparatedAt Δ R ∧ OAI.Falconer.NormalizedFiniteBallBound Δ s (K / (4 : ℝ) ^ s) R ∧ ∀ x ∈ R, x.ofLp (0 : Fin (2 : ℕ)) = y ∧ ∃ p ∈ S, p.ofLp (1 : Fin (2 : ℕ)) = Δ * x.ofLp (1 : Fin (2 : ℕ)) ∧ |p.ofLp (0 : Fin (2 : ℕ)) - x.ofLp (0 : Fin (2 : ℕ))| ≤ Δ := _c0.t119
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem projectionGapConstant_pos : ∀ {κ : ℝ}, (0 : ℝ) < κ → (0 : ℝ) < OAI.Falconer.projectionGapConstant κ := _c0.t120
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem quantitative_packet_points :     ∀ {δ Δ s K m M J B : ℝ},
      (0 : ℝ) < δ →
        (0 : ℝ) < Δ →
          δ ≤ Δ →
            (0 : ℝ) ≤ s →
              (1 : ℝ) ≤ K →
                (0 : ℝ) < m →
                  (0 : ℝ) < M →
                    (0 : ℝ) < J →
                      (0 : ℝ) < B →
                        ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))) (T : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))),
                          P.Nonempty →
                            ∀ (q : OAI.Falconer.Space (2 : ℕ) → OAI.Falconer.Space (2 : ℕ)) (a : OAI.Falconer.Space (2 : ℕ)),
                              (∀ x ∈ P, ∀ l ∈ T x, Dist.dist l (q l) ≤ Δ) →
                                (∀ x ∈ P, m ≤ (↑(T x).card : ℝ) ∧ (↑(T x).card : ℝ) ≤ M ∧ OAI.Falconer.FiniteSeparatedAt δ (T x) ∧ OAI.Falconer.NormalizedFiniteBallBound δ s K (T x) ∧ ∀ l ∈ T x, |l.ofLp (0 : Fin (2 : ℕ))| ≤ (1 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ OAI.Falconer.TubeIncident δ x l) →
                                  ∑ x ∈ P, (↑(T x).card : ℝ) ≤ (2 : ℝ) * J * B * (↑(OAI.Falconer.coarsePencilWeight P T q a) : ℝ) →
                                    ∃ A ⊆ P,
                                      A.Nonempty ∧
                                        m / ((4 : ℝ) * J * B * (K * Δ ^ s * M)) * (↑P.card : ℝ) ≤ (↑A.card : ℝ) ∧
                                          ∀ x ∈ A,
                                            have U := {l ∈ T x | q l = a};
                                            U.Nonempty ∧ m / ((4 : ℝ) * J * B) ≤ (↑U.card : ℝ) ∧ (↑U.card : ℝ) ≤ K * Δ ^ s * M ∧ OAI.Falconer.FiniteSeparatedAt δ U ∧ OAI.Falconer.NormalizedFiniteBallBound δ s (K * ((4 : ℝ) * J * B * M / m)) U ∧ ∀ l ∈ U, |l.ofLp (0 : Fin (2 : ℕ))| ≤ (1 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ |l.ofLp (0 : Fin (2 : ℕ)) - a.ofLp (0 : Fin (2 : ℕ))| ≤ Δ ∧ |l.ofLp (1 : Fin (2 : ℕ)) - a.ofLp (1 : Fin (2 : ℕ))| ≤ Δ ∧ OAI.Falconer.TubeIncident δ x l := _c0.t121
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem quantitative_uniform_linear_decomposition : ∀ {ε : ℝ}, (0 : ℝ) < ε → ∃ (τ : ℝ), (0 : ℝ) < τ ∧ ∀ (f : ℝ → ℝ), LipschitzWith (2 : NNReal) f → ∀ (a h : ℝ), (0 : ℝ) < h → ∃ (S : List (ℝ × ℝ)), (∃ (H : ℝ), (0 : ℝ) < H ∧ H ≤ h ∧ τ * h ≤ H ∧ ∀ c ∈ S, c.2 = H) ∧ List.Pairwise (fun (c d : ℝ × ℝ) => c.1 + c.2 ≤ d.1) S ∧ h * ((1 : ℝ) - ε) ≤ (List.map Prod.snd S).sum ∧ ∀ c ∈ S, a ≤ c.1 ∧ c.1 + c.2 ≤ a + h ∧ τ * h ≤ c.2 ∧ ∀ x ∈ Set.Icc c.1 (c.1 + c.2), |OAI.Falconer.intervalSecantError f c.1 c.2 x| ≤ ε * c.2 := _c0.t122
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem quarterEndpointSet_eq : ∀ (Q : OAI.Falconer.DyadicCube (2 : ℕ)) (C : Finset (OAI.Falconer.Regularization.CellPath (2 : ℕ))) (a b : ℕ) (p₀ : OAI.Falconer.Regularization.CellPath (2 : ℕ)), OAI.Falconer.quarterEndpointSet Q C a b p₀ = Finset.image OAI.Falconer.planarQuarter (OAI.Falconer.blockEndpointSet Q C a b p₀) := _c0.t123
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem quarterEndpointSet_geometry : ∀ {N a b : ℕ} (Q : OAI.Falconer.DyadicCube (2 : ℕ)), Q.side = (1 : ℝ) → ∀ C ⊆ OAI.Falconer.cubePaths (2 : ℕ) N, a ≤ b → b ≤ N → ∀ (p₀ : OAI.Falconer.Regularization.CellPath (2 : ℕ)), (OAI.Falconer.quarterEndpointSet Q C a b p₀).card = (OAI.Falconer.Regularization.prefixChildren C a b p₀).card ∧ (∀ x ∈ OAI.Falconer.quarterEndpointSet Q C a b p₀, |x.ofLp (0 : Fin (2 : ℕ))| ≤ (1 / 4 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ |x.ofLp (1 : Fin (2 : ℕ))| ≤ (1 / 4 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))) ∧ OAI.Falconer.FiniteSeparatedAt ((1 : ℝ) / (2 : ℝ) ^ (b - a + (2 : ℕ))) (OAI.Falconer.quarterEndpointSet Q C a b p₀) := _c0.t124
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem quarter_endpoint_scale_product : ∀ {N a b c : ℕ} (hac : a ≤ c) (hcb : c ≤ b)
    (Q : DyadicCube 2) (hQ : Q.side = 1) (C : Finset (CellPath 2))
    (hC : C ⊆ cubePaths 2 N) (hbN : b ≤ N) (p₀ : CellPath 2)
    (hp₀ : p₀ ∈ C.image (List.take a)) {s t K KP m M : ℝ}
    (hs : 0 ≤ s) (hK : 1 ≤ K) (hKP : 0 ≤ KP) (hm : 0 < m) (hM : 0 < M)
    (hball : ∀ r ∈ prefixChildren C a c p₀,
      NormalizedFiniteBallBound (1/(2:ℝ)^(b-c+2)) t KP (quarterEndpointSet Q C c b r))
    (V : Space 2 → Finset (Space 2))
    (hV : ∀ x ∈ quarterEndpointSet Q C a b p₀,
      m ≤ ((V x).card:ℝ) ∧ ((V x).card:ℝ) ≤ M ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^(b-a+2)) s K (V x) ∧
      ∀ l ∈ V x, |l 0| ≤ 1/2 ∧ TubeIncident (1/(2:ℝ)^(b-a+2)) x l),
    let P := quarterEndpointSet Q C a b p₀
    let D := quarterEndpointSet Q C a c p₀
    let ρ := 1/(2:ℝ)^(c-a+2)
    let δ' := 1/(2:ℝ)^(b-c+2)
    let Jv := Nat.log 2 (∑ x ∈ P, (V x).card)+1
    let Jg := Nat.log 2 (P.biUnion V).card+1
    ∃ L E F w : ℝ, 0 < L ∧ L ≤ 20*(Jg:ℝ)^2 ∧ E = 8*(Jv:ℝ)*(Jg:ℝ) ∧
      F = 2*E*M/m ∧ 0 < w ∧ ∃ R ⊆ D, R.Nonempty ∧ (D.card:ℝ) ≤ L*(R.card:ℝ) ∧
      ∃ U : Space 2 → Finset (Space 2),
        (∀ z ∈ R, w/(2*(Jg:ℝ)) ≤ ((U z).card:ℝ) ∧ ((U z).card:ℝ) ≤ 2*w ∧
          InBoundedLineChart (U z) ∧ FiniteSeparatedAt ρ (U z) ∧
          NormalizedFiniteBallBound ρ s ((2*(K*7^s)*(Jv:ℝ))*L) (U z) ∧
          ∀ l ∈ U z, |l 0| ≤ 1/2 ∧ TubeIncident ρ z l) ∧
        ∀ r ∈ prefixChildren C a c p₀, quarterEndpointPoint Q a p₀ r ∈ R →
          ∃ j : ℕ, ∃ P' ⊆ quarterEndpointSet Q C c b r,
            P'.Nonempty ∧ ((quarterEndpointSet Q C c b r).card:ℝ) ≤ (F*(Jg:ℝ))*(P'.card:ℝ) ∧
            (∀ x ∈ P', |x 0| ≤ 1/4 ∧ |x 1| ≤ 1/4) ∧ FiniteSeparatedAt δ' P' ∧
            NormalizedFiniteBallBound δ' t ((KP*F)*(Jg:ℝ)) P' ∧
            ∃ T : Space 2 → Finset (Space 2),
              (∀ x ∈ P', (T x).Nonempty ∧ InBoundedLineChart (T x) ∧
                FiniteSeparatedAt δ' (T x) ∧
                NormalizedFiniteBallBound δ' s (2*(((K*F)*3^s)*7^s)*(Jg:ℝ)) (T x) ∧
                (∀ l ∈ T x, |l 0| ≤ 1/2 ∧ TubeIncident δ' x l) ∧
                (m/(2*E))/(2*(Jg:ℝ)*(2:ℝ)^j) ≤ ((T x).card:ℝ) ∧
                ((T x).card:ℝ) ≤ M/(2:ℝ)^j) ∧
              (((R.biUnion U).card:ℝ)/(w/(2*(Jg:ℝ))))*
                (((P'.biUnion T).card:ℝ)/((m/(2*E))/(2*(Jg:ℝ)*(2:ℝ)^j))) ≤
                  (43264*(Jv:ℝ)*(Jg:ℝ)^3)*(((P.biUnion V).card:ℝ)/m) := _c0.t125
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem regular_coarse_preparation :     ∀ (n : ℕ) {s t K D : ℝ},
      (3 : ℕ) ≤ n →
        (0 : ℝ) ≤ s →
          s ≤ (1 : ℝ) →
            (0 : ℝ) ≤ t →
              t ≤ (2 : ℝ) →
                (1 : ℝ) ≤ K →
                  K ≤ D →
                    (80 : ℝ) ≤ D →
                      (13 : ℝ) * K ≤ D →
                        ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))) (V : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))),
                          P.Nonempty →
                            (∀ p ∈ P, |p.ofLp (0 : Fin (2 : ℕ))| ≤ (1 / 8 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ |p.ofLp (1 : Fin (2 : ℕ))| ≤ (1 / 8 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))) →
                              OAI.Falconer.NormalizedFiniteBallBound (((1 : ℝ) / (2 : ℝ) ^ n) ^ (2 : ℕ)) t K P →
                                (∀ p ∈ P, (V p).Nonempty ∧ OAI.Falconer.NormalizedFiniteBallBound (((1 : ℝ) / (2 : ℝ) ^ n) ^ (2 : ℕ)) s K (V p) ∧ ∀ l ∈ V p, |l.ofLp (0 : Fin (2 : ℕ))| ≤ (1 / 2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ OAI.Falconer.TubeIncident (((1 : ℝ) / (2 : ℝ) ^ n) ^ (2 : ℕ)) p l) →
                                  (↑(Nat.log (2 : ℕ) P.card + (1 : ℕ)) : ℝ) ≤ D →
                                    (↑(Nat.log (2 : ℕ) (∑ p ∈ P, (V p).card) + (1 : ℕ)) : ℝ) ≤ D →
                                      (↑(Finset.image (OAI.Falconer.coarsePlanarRound ((1 : ℝ) / (2 : ℝ) ^ (n + (3 : ℕ)))) P).card : ℝ) ≤ K / ((1 : ℝ) / (2 : ℝ) ^ n) ^ t →
                                        (↑(Finset.image (OAI.Falconer.coarsePlanarRound ((1 : ℝ) / (2 : ℝ) ^ (n + (3 : ℕ)))) (P.biUnion V)).card : ℝ) ≤ K / (((1 : ℝ) / (2 : ℝ) ^ (n + (3 : ℕ))) ^ s) ^ (2 : ℕ) →
                                          (↑(P.biUnion V).card : ℝ) ≤ K / (((1 : ℝ) / (2 : ℝ) ^ n) ^ s) ^ (4 : ℕ) →
                                            have Δ := (1 : ℝ) / (2 : ℝ) ^ n;
                                            have ρ := (1 : ℝ) / (2 : ℝ) ^ (n + (3 : ℕ));
                                            have S := fun (c : OAI.Falconer.Space (2 : ℕ)) => {p ∈ P | OAI.Falconer.coarsePlanarRound ρ p = c};
                                            have J := Nat.log (2 : ℕ) (∑ p ∈ P, (V p).card) + (1 : ℕ);
                                            ∃ C ⊆ Finset.image (OAI.Falconer.coarsePlanarRound ρ) P,
                                              C.Nonempty ∧
                                                OAI.Falconer.InBoundedLineChart C ∧
                                                  OAI.Falconer.FiniteSeparatedAt ρ C ∧
                                                    OAI.Falconer.NormalizedFiniteBallBound ρ t (D ^ (5 : ℕ)) C ∧
                                                      (∀ c ∈ C, (S c).Nonempty ∧ (∀ p ∈ S c, |p.ofLp (0 : Fin (2 : ℕ)) - c.ofLp (0 : Fin (2 : ℕ))| ≤ Δ ∧ |p.ofLp (1 : Fin (2 : ℕ)) - c.ofLp (1 : Fin (2 : ℕ))| ≤ Δ) ∧ OAI.Falconer.NormalizedFiniteBallBound Δ t (D ^ (5 : ℕ)) (Finset.image (OAI.Falconer.localPacketPoint Δ (c.ofLp (0 : Fin (2 : ℕ))) (c.ofLp (1 : Fin (2 : ℕ)))) (S c))) ∧
                                                        ∃ (T : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))),
                                                          (∀ c ∈ C, (T c).Nonempty ∧ OAI.Falconer.InBoundedLineChart (T c) ∧ OAI.Falconer.FiniteSeparatedAt ρ (T c) ∧ OAI.Falconer.NormalizedFiniteBallBound ρ s (D ^ (5 : ℕ)) (T c) ∧ ∀ a ∈ T c, OAI.Falconer.TubeIncident ρ c a ∧ ∑ p ∈ S c, (↑(V p).card : ℝ) ≤ (2 : ℝ) * (↑J : ℝ) * (↑(T c).card : ℝ) * (↑(OAI.Falconer.coarsePencilWeight (S c) V (fun (l : OAI.Falconer.Space (2 : ℕ)) => OAI.Falconer.roundedIncidentLine ρ c (l.ofLp (0 : Fin (2 : ℕ)))) a) : ℝ)) ∧
                                                            (↑(C.biUnion T).card : ℝ) ≤ D / (ρ ^ s) ^ (2 : ℕ) ∧
                                                              (↑(C.biUnion T).card : ℝ) ≤ (13 : ℝ) * (↑(P.biUnion V).card : ℝ) ∧
                                                                have G := OAI.Falconer.fineCoarsePacket ρ C fun (c : OAI.Falconer.Space (2 : ℕ)) => (S c).biUnion V;
                                                                (∀ a ∈ C.biUnion T, (G a).Nonempty ∧ (G a).card ≤ (P.biUnion V).card) ∧ ∑ a ∈ C.biUnion T, (↑(G a).card : ℝ) ≤ D / (Δ ^ s) ^ (4 : ℕ) ∧ (∀ c ∈ C, ∀ p ∈ S c, ∀ l ∈ V p, l ∈ G (OAI.Falconer.roundedIncidentLine ρ c (l.ofLp (0 : Fin (2 : ℕ))))) ∧ ∀ c ∈ C, ∀ p ∈ S c, ∀ l ∈ V p, Dist.dist l (OAI.Falconer.roundedIncidentLine ρ c (l.ofLp (0 : Fin (2 : ℕ)))) ≤ Δ := _c0.t126
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem regular_refinement_coarse_bound : ∀ (N k : ℕ) {s t u β D m : ℝ}, (3 : ℕ) ≤ N → (80 : ℝ) ≤ D → (0 : ℝ) < m → (0 : ℝ) ≤ s → s ≤ (1 : ℝ) → s < t → (0 : ℝ) ≤ u → u < t → (0 : ℝ) < β → β < (1 : ℝ) → u = s * ((1 : ℝ) - β) + (2 : ℝ) * β → OAI.Falconer.planarPotentialConstant s t ≤ D → OAI.Falconer.planarPotentialConstant u t ≤ D → ∀ (C P U₀ : Finset (OAI.Falconer.Space (2 : ℕ))) (T V G : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), ∀ c ∈ C, P.Nonempty → OAI.Falconer.InBoundedLineChart C → OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ (N + (3 : ℕ))) t D C → (∀ x ∈ C, m / D ≤ (↑(T x).card : ℝ) ∧ (↑(T x).card : ℝ) ≤ D * m ∧ OAI.Falconer.InBoundedLineChart (T x) ∧ OAI.Falconer.FiniteSeparatedAt ((1 : ℝ) / (2 : ℝ) ^ (N + (3 : ℕ))) (T x) ∧ OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ (N + (3 : ℕ))) s D (T x) ∧ ∀ l ∈ T x, OAI.Falconer.TubeIncident ((1 : ℝ) / (2 : ℝ) ^ (N + (3 : ℕ))) x l) → (∀ p ∈ P, |p.ofLp (0 : Fin (2 : ℕ)) - c.ofLp (0 : Fin (2 : ℕ))| ≤ (1 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) / (2 : ℝ) ^ N / (4 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ |p.ofLp (1 : Fin (2 : ℕ)) - c.ofLp (1 : Fin (2 : ℕ))| ≤ (1 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))) / (2 : ℝ) ^ N / (4 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))) → OAI.Falconer.NormalizedFiniteBallBound ((1 : ℝ) / (2 : ℝ) ^ N) t D (Finset.image (OAI.Falconer.localPacketPoint ((1 : ℝ) / (2 : ℝ) ^ N) (c.ofLp (0 : Fin (2 : ℕ))) (c.ofLp (1 : Fin (2 : ℕ)))) P) → (∀ p ∈ P, (1 : ℝ) / (D * (((1 : ℝ) / (2 : ℝ) ^ N) ^ s) ^ (2 : ℕ)) ≤ (↑(V p).card : ℝ) ∧ (↑(V p).card : ℝ) ≤ D / (((1 : ℝ) / (2 : ℝ) ^ N) ^ s) ^ (2 : ℕ) ∧ OAI.Falconer.NormalizedFiniteBallBound (((1 : ℝ) / (2 : ℝ) ^ N) ^ (2 : ℕ)) s D (V p) ∧ ∀ l ∈ V p, |l.ofLp (0 : Fin (2 : ℕ))| ≤ (1 / 2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ OAI.Falconer.TubeIncident (((1 : ℝ) / (2 : ℝ) ^ N) ^ (2 : ℕ)) p l) → (∀ p ∈ P, ∀ l ∈ V p, ∃ a ∈ T c, l ∈ G a) → (∀ a ∈ C.biUnion T, (2 : ℕ) ^ k ≤ (G a).card ∧ (G a).card < (2 : ℕ) ^ (k + (1 : ℕ))) → ∑ a ∈ C.biUnion T, (↑(G a).card : ℝ) ≤ (13 : ℝ) * (↑U₀.card : ℝ) → (↑U₀.card : ℝ) ≤ D / (((1 : ℝ) / (2 : ℝ) ^ N) ^ s) ^ (4 : ℕ) → ((↑(C.biUnion T).card : ℝ) * (((1 : ℝ) / (2 : ℝ) ^ (N + (3 : ℕ))) ^ s) ^ (2 : ℕ)) ^ β ≤ D ^ (37 : ℕ) := _c0.t127
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem regular_refinement_preparation : ∀ (n : ℕ) {s t K D : ℝ}, (3 : ℕ) ≤ n → (0 : ℝ) ≤ s → s ≤ (1 : ℝ) → (0 : ℝ) ≤ t → t ≤ (2 : ℝ) → (1 : ℝ) ≤ K → K ≤ D → (80 : ℝ) ≤ D → ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))) (V : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), P.Nonempty → (∀ p ∈ P, |p.ofLp (0 : Fin (2 : ℕ))| ≤ (1 / 8 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ |p.ofLp (1 : Fin (2 : ℕ))| ≤ (1 / 8 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ)))) → OAI.Falconer.NormalizedFiniteBallBound (((1 : ℝ) / (2 : ℝ) ^ n) ^ (2 : ℕ)) t K P → (∀ p ∈ P, (1 : ℝ) / (D * (((1 : ℝ) / (2 : ℝ) ^ n) ^ s) ^ (2 : ℕ)) ≤ (↑(V p).card : ℝ) ∧ (↑(V p).card : ℝ) ≤ D / (((1 : ℝ) / (2 : ℝ) ^ n) ^ s) ^ (2 : ℕ) ∧ OAI.Falconer.NormalizedFiniteBallBound (((1 : ℝ) / (2 : ℝ) ^ n) ^ (2 : ℕ)) s K (V p) ∧ ∀ l ∈ V p, |l.ofLp (0 : Fin (2 : ℕ))| ≤ (1 / 2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ OAI.Falconer.TubeIncident (((1 : ℝ) / (2 : ℝ) ^ n) ^ (2 : ℕ)) p l) → (↑(Nat.log (2 : ℕ) P.card + (1 : ℕ)) : ℝ) ≤ D → (↑(Nat.log (2 : ℕ) (∑ p ∈ P, (V p).card) + (1 : ℕ)) : ℝ) ≤ D → (↑(Nat.log (2 : ℕ) ((13 : ℕ) * (P.biUnion V).card) + (1 : ℕ)) : ℝ) ≤ D → (↑(Finset.image (OAI.Falconer.coarsePlanarRound ((1 : ℝ) / (2 : ℝ) ^ (n + (3 : ℕ)))) P).card : ℝ) ≤ K / ((1 : ℝ) / (2 : ℝ) ^ n) ^ t → Nonempty (OAI.Falconer.RegularRefinementData n s t (D ^ (40 : ℕ)) P V) := _c0.t128
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem robust_projection_subset :     ∀ (N : ℕ) {s t KI KP c ρ : ℝ},
      (0 : ℝ) ≤ s →
        s < t →
          (0 : ℝ) ≤ KI →
            (0 : ℝ) ≤ KP →
              |c| ≤ (1 : ℝ) →
                (0 : ℝ) < ρ →
                  ∀ (P A : Finset (OAI.Falconer.Space (2 : ℕ))),
                    P.Nonempty →
                      OAI.Falconer.InBoundedLineChart P →
                        A ⊆ P →
                          ρ * (↑P.card : ℝ) ≤ (↑A.card : ℝ) →
                            OAI.Falconer.planarProjectionEnergy N s c P ≤ (2 : ℝ) * OAI.Falconer.projectionEnergyBudget N s t KI KP * (↑P.card : ℝ) ^ (2 : ℕ) →
                              have γ := (1 : ℝ) / (2 : ℝ) ^ N / (4 : ℝ);
                              have K := OAI.Falconer.projectedSubsetSampleConstant N s t KI KP ρ;
                              ∃ (Q : Finset (OAI.Falconer.Space (2 : ℕ))), Q.Nonempty ∧ Q ⊆ Finset.image (fun (x : OAI.Falconer.Space (2 : ℕ)) => OAI.Falconer.rowPoint (0 : ℝ) (OAI.Falconer.lineParameterProjection c x / (4 : ℝ))) A ∧ OAI.Falconer.FiniteSeparatedAt γ Q ∧ OAI.Falconer.NormalizedFiniteBallBound γ s K Q ∧ (1 : ℝ) ≤ K * γ ^ s * (↑Q.card : ℝ) ∧ Q.card ≤ ⌈γ ^ (-s)⌉₊ ∧ ∀ x ∈ Q, x.ofLp (0 : Fin (2 : ℕ)) = (0 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ |x.ofLp (1 : Fin (2 : ℕ))| ≤ (1 / 2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))) := _c0.t132
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem sampling_ceil_size : ∀ {δ s : ℝ}, (0 : ℝ) < δ → δ ≤ (1 : ℝ) → (0 : ℝ) ≤ s → (0 : ℕ) < ⌈δ ^ (-s)⌉₊ ∧ (1 : ℝ) ≤ (↑⌈δ ^ (-s)⌉₊ : ℝ) * δ ^ s ∧ (↑⌈δ ^ (-s)⌉₊ : ℝ) * δ ^ s ≤ (2 : ℝ) := _c0.t134
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem selected_points_card_lower : ∀ {ι : Type 0} [DecidableEq ι] (D : Finset ι) (p : ι → OAI.Falconer.Space (2 : ℕ)) (P : Finset (OAI.Falconer.Space (2 : ℕ))) {δ L : ℝ}, (∀ i ∈ D, ∃ x ∈ P, Dist.dist (p i) x ≤ δ) → (∀ x ∈ P, (↑{i ∈ D | Dist.dist (p i) x ≤ δ}.card : ℝ) ≤ L) → (↑D.card : ℝ) ≤ (↑P.card : ℝ) * L := _c0.t137
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem tube_residual_le : ∀ {δ : ℝ}, (0 : ℝ) ≤ δ → ∀ {x l : OAI.Falconer.Space (2 : ℕ)}, |l.ofLp (0 : Fin (2 : ℕ))| ≤ (1 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) → OAI.Falconer.TubeIncident δ x l → |x.ofLp (1 : Fin (2 : ℕ)) - l.ofLp (0 : Fin (2 : ℕ)) * x.ofLp (0 : Fin (2 : ℕ)) - l.ofLp (1 : Fin (2 : ℕ))| ≤ (2 : (fun (x : Fin (2 : ℕ)) => ℝ) (1 : Fin (2 : ℕ))) * δ := _c0.t146
end OAI.Falconer
namespace OAI.Falconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem uniform_pencil_size_band :     ∀ {δ t K : ℝ},
      (0 : ℝ) ≤ δ →
        (0 : ℝ) ≤ K →
          ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))) (T : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))),
            P.Nonempty →
              OAI.Falconer.NormalizedFiniteBallBound δ t K P →
                (∀ x ∈ P, (T x).Nonempty) →
                  have J := Nat.log (2 : ℕ) (P.biUnion T).card + (1 : ℕ);
                  ∃ (k : ℕ), ∃ R ⊆ P, R.Nonempty ∧ (↑P.card : ℝ) ≤ (↑J : ℝ) * (↑R.card : ℝ) ∧ OAI.Falconer.NormalizedFiniteBallBound δ t (K * (↑J : ℝ)) R ∧ ∀ x ∈ R, (2 : ℝ) ^ k ≤ (↑(T x).card : ℝ) ∧ (↑(T x).card : ℝ) ≤ (2 : ℝ) * (2 : ℝ) ^ k := _c0.t147
end OAI.Falconer
namespace OAI.PlanarFalconer.DyadicSquare
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem box_area : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (MeasureTheory.MeasureSpace.volume.prod MeasureTheory.MeasureSpace.volume : Set (ℝ × ℝ) → ENNReal) Q.box = ENNReal.ofReal Q.side * ENNReal.ofReal Q.side := _c0.t148
end OAI.PlanarFalconer.DyadicSquare
namespace OAI.PlanarFalconer.DyadicSquare
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem box_measurable : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), MeasurableSet Q.box := _c0.t149
end OAI.PlanarFalconer.DyadicSquare
namespace OAI.PlanarFalconer.DyadicSquare
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem boxes_disjoint : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ {p q : List (Bool × Bool)}, p.length = q.length → p ≠ q → Disjoint (Q.descendant p).box (Q.descendant q).box := _c0.t150
end OAI.PlanarFalconer.DyadicSquare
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
theorem blockDepth_antitone : ∀ (N B : ℕ), Antitone (OAI.PlanarFalconer.blockDepth N B) := _c0.t158
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem blockDepth_brackets :     ∀ {N n B : ℕ},
      n ≤ N →
        (0 : ℕ) < B →
          have i := (N - n) / B;
          i < N / B + (1 : ℕ) ∧ OAI.PlanarFalconer.blockDepth N B (i + (1 : ℕ)) ≤ n ∧ n ≤ OAI.PlanarFalconer.blockDepth N B i ∧ OAI.PlanarFalconer.blockDepth N B i - n ≤ B ∧ n - OAI.PlanarFalconer.blockDepth N B (i + (1 : ℕ)) ≤ B := _c0.t159
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem blockDepth_terminal : ∀ (N : ℕ) {B : ℕ}, (0 : ℕ) < B → OAI.PlanarFalconer.blockDepth N B (N / B + (1 : ℕ)) = (0 : ℕ) := _c0.t160
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem block_final_bin_eq : ∀ (L : Finset OAI.PlanarFalconer.CellPath) (N B : ℕ) (f : OAI.PlanarFalconer.CellPath → List ℕ) {i K : ℕ}, i < K → ∀ {p q : OAI.PlanarFalconer.CellPath}, OAI.PlanarFalconer.blockLabel L N B f K p = OAI.PlanarFalconer.blockLabel L N B f K q → Nat.log (2 : ℕ) (OAI.PlanarFalconer.labeledChildren L (OAI.PlanarFalconer.blockLabel L N B f K) (OAI.PlanarFalconer.blockDepth N B (i + (1 : ℕ))) (OAI.PlanarFalconer.blockDepth N B i) p).card = Nat.log (2 : ℕ) (OAI.PlanarFalconer.labeledChildren L (OAI.PlanarFalconer.blockLabel L N B f K) (OAI.PlanarFalconer.blockDepth N B (i + (1 : ℕ))) (OAI.PlanarFalconer.blockDepth N B i) q).card := _c0.t161
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem child_bin_le : ∀ {N a b : ℕ}, a ≤ b → b ≤ N → ∀ {L : Finset OAI.PlanarFalconer.CellPath}, L ⊆ OAI.PlanarFalconer.dyadicPaths N → ∀ (f : OAI.PlanarFalconer.CellPath → List ℕ) (p : OAI.PlanarFalconer.CellPath), Nat.log (2 : ℕ) (OAI.PlanarFalconer.labeledChildren L f a b p).card ≤ (2 : ℕ) * (b - a) := _c0.t162
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem classLeaves_disjoint : ∀ (L : Finset (List (Bool × Bool))) (f : List (Bool × Bool) → List ℕ) {T U : List ℕ}, T ≠ U → Disjoint (OAI.PlanarFalconer.classLeaves L f T) (OAI.PlanarFalconer.classLeaves L f U) := _c0.t163
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem discarded_classes_mass : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (L : Finset (List (Bool × Bool))) (f : List (Bool × Bool) → List ℕ) (t : ENNReal), (μ : Set OAI.PlanarFalconer.Plane → ENNReal) (⋃ T ∈ {T ∈ Finset.image f L | (OAI.PlanarFalconer.classMeasure Q μ L f T : Set OAI.PlanarFalconer.Plane → ENNReal) Set.univ < t}, OAI.PlanarFalconer.leafUnion Q (OAI.PlanarFalconer.classLeaves L f T)) ≤ (↑(Finset.image f L).card : ENNReal) * t := _c0.t169
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem discarded_leaves_mass : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (N : ℕ) (t : ENNReal), (μ : Set OAI.PlanarFalconer.Plane → ENNReal) (OAI.PlanarFalconer.leafUnion Q (OAI.PlanarFalconer.dyadicPaths N \ OAI.PlanarFalconer.retainedLeaves Q μ N t)) ≤ (4 : ENNReal) ^ N * t := _c0.t170
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem dyadic_ball_measure_le : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane), (μ : Set OAI.PlanarFalconer.Plane → ENNReal) Q.carrierᶜ = (0 : ENNReal) → ∀ (s C : ℝ), (0 : ℝ) ≤ C → ∀ (n : ℕ), (∀ (p : List (Bool × Bool)), p.length = n → (μ : Set OAI.PlanarFalconer.Plane → ENNReal) (Q.descendant p).carrier ≤ ENNReal.ofReal (C * (Q.descendant p).side ^ s)) → ∀ (x : OAI.PlanarFalconer.Plane) {r : ℝ}, r ≤ Q.side / (2 : ℝ) ^ n → (μ : Set OAI.PlanarFalconer.Plane → ENNReal) (Metric.ball x r) ≤ ENNReal.ofReal ((16 : ℝ) * C * (Q.side / (2 : ℝ) ^ n) ^ s) := _c0.t174
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem exists_bounded_regularization_control : ∀ {lam : ℝ}, (0 : ℝ) < lam → ∃ (H : ℕ) (N₀ : ℕ), (0 : ℕ) < H ∧ (↑H : ℝ) ≤ (1 : ℝ) / lam + (2 : ℝ) ∧ ∀ N ≥ N₀, (0 : ℕ) < N ∧ (0 : ℕ) < N / H ∧ N / (N / H) + (1 : ℕ) ≤ (2 : ℕ) * H ∧ (↑(N / H) : ℝ) ≤ lam * (↑N : ℝ) ∧ (2 : ℝ) ^ (N / (N / H) + (2 : ℕ)) ≤ ((2 : ℝ) ^ N) ^ lam := _c0.t175
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem exists_dyadic_probability_sequence : ∀ (E : Set OAI.PlanarFalconer.Plane), IsCompact E → ∀ {s : NNReal}, (0 : NNReal) < s → (↑s : ENNReal) < dimH E → ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → E ⊆ Q.carrier → ∃ (c : ℝ), (0 : ℝ) < c ∧ ∃ (ζ : ℕ → MeasureTheory.ProbabilityMeasure OAI.PlanarFalconer.Plane), ∀ (K : ℕ), ((↑(ζ K) : MeasureTheory.Measure OAI.PlanarFalconer.Plane) : Set OAI.PlanarFalconer.Plane → ENNReal) Eᶜ = (0 : ENNReal) ∧ ∀ (p : List (Bool × Bool)), p.length ≤ K → ((↑(ζ K) : MeasureTheory.Measure OAI.PlanarFalconer.Plane) : Set OAI.PlanarFalconer.Plane → ENNReal) (Q.descendant p).carrier ≤ ENNReal.ofReal (c⁻¹ * (Q.descendant p).side ^ (↑s : ℝ)) := _c0.t176
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem labeledChildren_nonempty : ∀ {L : Finset OAI.PlanarFalconer.CellPath} (f : OAI.PlanarFalconer.CellPath → List ℕ) (a b : ℕ) {p : OAI.PlanarFalconer.CellPath}, p ∈ L → (OAI.PlanarFalconer.labeledChildren L f a b p).Nonempty := _c0.t179
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem leafBinEndpoint_pos : ∀ (N k : ℕ), (0 : ℝ) < OAI.PlanarFalconer.leafBinEndpoint N k := _c0.t180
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
theorem measure_leafUnion : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) {N : ℕ} {L : Finset (List (Bool × Bool))}, L ⊆ OAI.PlanarFalconer.dyadicPaths N → (μ : Set OAI.PlanarFalconer.Plane → ENNReal) (OAI.PlanarFalconer.leafUnion Q L) = ∑ p ∈ L, (μ : Set OAI.PlanarFalconer.Plane → ENNReal) (Q.descendant p).carrier := _c0.t184
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem mem_dyadicPaths : ∀ (n : ℕ) (p : List (Bool × Bool)), p ∈ OAI.PlanarFalconer.dyadicPaths n ↔ p.length = n := _c0.t185
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer.mem_dyadicPaths
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem _simp_1 : ∀ (n : ℕ) (p : List (Bool × Bool)), (p ∈ OAI.PlanarFalconer.dyadicPaths n) = (p.length = n) := _c0.t186
end OAI.PlanarFalconer.mem_dyadicPaths
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem normalizedClass_probability : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure μ] (L : Finset (List (Bool × Bool))) (f : List (Bool × Bool) → List ℕ) (T : List ℕ), (OAI.PlanarFalconer.classMeasure Q μ L f T : Set OAI.PlanarFalconer.Plane → ENNReal) Set.univ ≠ (0 : ENNReal) → MeasureTheory.IsProbabilityMeasure (OAI.PlanarFalconer.normalizedClass Q μ L f T) := _c0.t188
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem plane_coordinate_dist_le : ∀ (z x : OAI.PlanarFalconer.Plane) (i : Fin (2 : ℕ)), |z.ofLp i - x.ofLp i| ≤ Dist.dist z x := _c0.t189
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem regularization_label_count : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (N B : ℕ), (Finset.image (OAI.PlanarFalconer.regularizationLabel Q μ N B) (OAI.PlanarFalconer.regularizationLeaves Q μ N)).card ≤ ((2 : ℕ) * N + (1 : ℕ)) ^ (N / B + (1 : ℕ)) * ((4 : ℕ) * N + (1 : ℕ)) := _c0.t190
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem regularization_label_mass_bin : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (N B : ℕ) {p q : OAI.PlanarFalconer.CellPath}, OAI.PlanarFalconer.regularizationLabel Q μ N B p = OAI.PlanarFalconer.regularizationLabel Q μ N B q → OAI.PlanarFalconer.leafMassBin N ((μ : Set OAI.PlanarFalconer.Plane → ENNReal) (Q.descendant p).carrier).toReal = OAI.PlanarFalconer.leafMassBin N ((μ : Set OAI.PlanarFalconer.Plane → ENNReal) (Q.descendant q).carrier).toReal := _c0.t191
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem retained_leaf_mass_bin_bounds :     ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsProbabilityMeasure μ] (N : ℕ) {p : List (Bool × Bool)},
      p ∈ OAI.PlanarFalconer.retainedLeaves Q μ N ((2 : ENNReal) ^ ((4 : ℕ) * N))⁻¹ →
        have w := ((μ : Set OAI.PlanarFalconer.Plane → ENNReal) (Q.descendant p).carrier).toReal;
        OAI.PlanarFalconer.leafBinEndpoint N (OAI.PlanarFalconer.leafMassBin N w) ≤ w ∧ w < (2 : ℝ) * OAI.PlanarFalconer.leafBinEndpoint N (OAI.PlanarFalconer.leafMassBin N w) := _c0.t192
end OAI.PlanarFalconer
namespace OAI.PlanarFalconer
open scoped ENNReal BigOperators FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate in
theorem take_eq_of_take_eq : ∀ {p q : OAI.PlanarFalconer.CellPath} {a c : ℕ}, c ≤ a → List.take a p = List.take a q → List.take c p = List.take c q := _c0.t195
end OAI.PlanarFalconer
end
section
namespace OAI
namespace Falconer
theorem directed_local_packet_row (N : ℕ) {s t KI KP ρ y a c b : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hKI : 0 ≤ KI) (hKP : 0 ≤ KP) (hρ : 0 < ρ)
    (hc : |c| ≤ 1) (P A : Finset (Space 2)) (hP : P.Nonempty) (hAP : A ⊆ P)
    (hsize : ρ*(P.card:ℝ) ≤ (A.card:ℝ))
    (hcell : ∀ p ∈ P, |p 0-y| ≤ 1/(2:ℝ)^N ∧ |p 1-a| ≤ 1/(2:ℝ)^N)
    (henergy : planarProjectionEnergy N s c
      (P.image (localPacketPoint (1/(2:ℝ)^N) y a)) ≤
      2*projectionEnergyBudget N s t KI KP*(P.card:ℝ)^2) :
    let Δ := 1/(2:ℝ)^N
    let K := projectedSubsetSampleConstant N s t KI KP ρ/(4:ℝ)^s
    ∃ R : Finset (Space 2), R.Nonempty ∧
      R.card ≤ Nat.ceil ((Δ/4)^(-s)) ∧ FiniteSeparatedAt Δ R ∧
      NormalizedFiniteBallBound Δ s K R ∧ 1 ≤ K*Δ^s*(R.card:ℝ) ∧
      ∀ x ∈ R, x 0 = y ∧ ∃ p ∈ A,
        p 1+c*p 0-b = Δ*x 1 ∧ |p 0-x 0| ≤ Δ := by
  dsimp only
  let Δ := 1/(2:ℝ)^N
  let F := localPacketPoint Δ y a
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ1 : Δ ≤ 1 := (div_le_one (by positivity : (0:ℝ) < (2:ℝ)^N)).2
    (one_le_pow₀ (by norm_num))
  have hcardP : (P.image F).card = P.card :=
    Finset.card_image_of_injective _ (localPacketPoint_injective hΔ y a)
  have hcardA : (A.image F).card = A.card :=
    Finset.card_image_of_injective _ (localPacketPoint_injective hΔ y a)
  have hsize' : ρ*((P.image F).card:ℝ) ≤ ((A.image F).card:ℝ) := by
    rwa [hcardP,hcardA]
  have henergy' : planarProjectionEnergy N s c (P.image F) ≤
      2*projectionEnergyBudget N s t KI KP*((P.image F).card:ℝ)^2 := by
    rwa [hcardP]
  obtain ⟨Q,hQ,hQA,hsep,hreg,_,hcardQ,_⟩ := robust_projection_subset N hs hst hKI hKP hc hρ
    (P.image F) (A.image F) (hP.image _)
    (localPacketPoint_chart hΔ P hcell) (Finset.image_subset_image hAP) hsize' henergy'
  let S := A.image (packetCenterPoint c b)
  let a' := a+c*y-b
  have hQS : Q ⊆ S.image (fun p => rowPoint 0 ((p 1-a')/(4*Δ))) := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (hQA hq)
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_image.mpr ⟨packetCenterPoint c b p,Finset.mem_image.mpr ⟨p,hp,rfl⟩,?_⟩
    have he : lineParameterProjection c (F p)/4 =
        (packetCenterPoint c b p 1-a')/(4*Δ) := by
      dsimp [F,localPacketPoint,lineParameterProjection,packetCenterPoint,a']
      field_simp
      ring
    rw [he]
  have hnear : ∀ p ∈ S, |p 0-y| ≤ Δ := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact (hcell q (hAP hq)).1
  obtain ⟨R,hR,hRQ,hRsep,hRreg,hrep⟩ := projected_packet_row hΔ S Q hQ hQS hnear hsep hreg
  refine ⟨R,hR,?_,hRsep,hRreg,finite_ball_bound_card_lower hΔ hΔ1 hR hRreg,?_⟩
  · rwa [hRQ]
  · intro x hx
    obtain ⟨hx0,p,hp,hp1,hp0⟩ := hrep x hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hx0,q,hq,hp1,hp0⟩
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem directed_sampled_packet_rows (n : ℕ) {s t KI KP ρ D c b : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hKI : 0 ≤ KI) (hKP : 0 ≤ KP) (hρ : 0 < ρ)
    (hc : |c| ≤ 1) (hD : 0 ≤ D) (hbudget : projectedSubsetSampleConstant n s t KI KP ρ ≤ D)
    (Y : Finset ℝ) (P A : ℝ → Finset (Space 2)) (a : ℝ → ℝ)
    (S : Finset (Space 2))
    (hdata : ∀ y ∈ Y, (P y).Nonempty ∧ A y ⊆ P y ∧ A y ⊆ S ∧
      ρ*((P y).card:ℝ) ≤ ((A y).card:ℝ) ∧
      (∀ p ∈ P y, |p 0-y| ≤ 1/(2:ℝ)^n ∧ |p 1-a y| ≤ 1/(2:ℝ)^n) ∧
      planarProjectionEnergy n s c ((P y).image (localPacketPoint (1/(2:ℝ)^n) y (a y))) ≤
        2*projectionEnergyBudget n s t KI KP*((P y).card:ℝ)^2) :
    let Δ := 1/(2:ℝ)^n
    let α := Δ/4
    ∃ R : ℝ → Finset (Space 2), ∀ y ∈ Y,
      (R y).Nonempty ∧ FiniteSeparatedAt Δ (R y) ∧
      NormalizedFiniteBallBound Δ s D (R y) ∧
      1 ≤ D*α^s*((R y).card:ℝ) ∧ (R y).card ≤ Nat.ceil (α^(-s)) ∧
      ∀ x ∈ R y, x 0 = y ∧ ∃ p ∈ S, p 1+c*p 0-b = Δ*x 1 ∧ |p 0-x 0| ≤ Δ := by
  dsimp only
  let Δ := 1/(2:ℝ)^n
  let α := Δ/4
  let K := projectedSubsetSampleConstant n s t KI KP ρ
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hα : 0 < α := by dsimp [α]; positivity
  have h4 : (1:ℝ) ≤ (4:ℝ)^s := Real.one_le_rpow (by norm_num) hs
  have h4p : 0 < (4:ℝ)^s := Real.rpow_pos_of_pos (by norm_num) _
  have hK : K/(4:ℝ)^s ≤ D := (div_le_iff₀ h4p).2
    (hbudget.trans (le_mul_of_one_le_right hD h4))
  have hlocal (y : ℝ) (hy : y ∈ Y) := directed_local_packet_row n (c := c) (b := b) hs hst hKI hKP hρ hc
    (P y) (A y) (hdata y hy).1 (hdata y hy).2.1 (hdata y hy).2.2.2.1
    (hdata y hy).2.2.2.2.1 (hdata y hy).2.2.2.2.2
  let R : ℝ → Finset (Space 2) := fun y =>
    if hy : y ∈ Y then Classical.choose (hlocal y hy) else ∅
  refine ⟨R,?_⟩
  intro y hy
  have hr := Classical.choose_spec (hlocal y hy)
  have heR : R y = Classical.choose (hlocal y hy) := dif_pos hy
  rw [← heR] at hr
  obtain ⟨hne,hcard,hsep,hreg,hlow,hrep⟩ := hr
  have hcoef : (K/(4:ℝ)^s)*Δ^s = K*α^s := by
    have he : Δ = 4*α := by dsimp [α]; ring
    rw [he,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hα.le]
    field_simp
  have hlow' : 1 ≤ K*α^s*((R y).card:ℝ) := by
    change 1 ≤ (K/(4:ℝ)^s)*Δ^s*((R y).card:ℝ) at hlow
    rwa [hcoef] at hlow
  refine ⟨hne,hsep,?_,?_,hcard,?_⟩
  · intro z r hdr hr1
    have hr0 : 0 ≤ r := hΔ.le.trans hdr
    exact (hreg z r hdr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hr0 _)) (Nat.cast_nonneg _))
  · exact hlow'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg hα.le _)) (Nat.cast_nonneg _))
  · intro x hx
    obtain ⟨hx0,p,hp,hp1,hp0⟩ := hrep x hx
    exact ⟨hx0,p,(hdata y hy).2.2.1 hp,hp1,hp0⟩
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem half_power_rpow_exp (N : ℕ) (s : ℝ) :
    ((1/2:ℝ)^N)^s = Real.exp (-s*(N:ℝ)*Real.log 2) := by
  rw [Real.rpow_def_of_pos (by positivity),Real.log_pow,
    Real.log_div (by norm_num) (by norm_num),Real.log_one]
  congr 1
  ring
theorem sampled_row_cardinality_bounds (N : ℕ) {s ε : ℝ} (hs : 0 ≤ s)
    (hD : 2 ≤ Real.exp (ε*(N:ℝ)*Real.log 2)) :
    let α := (1/2:ℝ)^N
    let D := Real.exp (ε*(N:ℝ)*Real.log 2)
    ((Nat.ceil (α^(-s)):ℕ):ℝ) ≤ Real.exp ((s+ε)*(N:ℝ)*Real.log 2) ∧
      ∀ m : ℝ, 1 ≤ D*α^s*m → Real.exp ((s-ε)*(N:ℝ)*Real.log 2) ≤ m := by
  dsimp only
  let α := (1/2:ℝ)^N
  let D := Real.exp (ε*(N:ℝ)*Real.log 2)
  let L := Real.exp ((s-ε)*(N:ℝ)*Real.log 2)
  let U := Real.exp ((s+ε)*(N:ℝ)*Real.log 2)
  have hα : 0 < α := by dsimp [α]; positivity
  have hα1 : α ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hαs : 0 < α^s := Real.rpow_pos_of_pos hα _
  have hU : U*α^s = D := by
    change Real.exp ((s+ε)*(N:ℝ)*Real.log 2)*((1/2:ℝ)^N)^s = _
    rw [half_power_rpow_exp,← Real.exp_add]
    congr 1
    ring
  have hL : (D*α^s)*L = 1 := by
    change (Real.exp (ε*(N:ℝ)*Real.log 2)*((1/2:ℝ)^N)^s)*
      Real.exp ((s-ε)*(N:ℝ)*Real.log 2) = 1
    rw [half_power_rpow_exp,← Real.exp_add,← Real.exp_add]
    convert Real.exp_zero using 1
    congr 1
    ring
  constructor
  · have hh := (sampling_ceil_size hα hα1 hs).2.2
    apply (mul_le_mul_iff_left₀ hαs).1
    change ((Nat.ceil (α^(-s)):ℕ):ℝ)*α^s ≤ U*α^s
    rw [hU]
    exact hh.trans hD
  · intro m hm
    have hc : 0 < D*α^s := mul_pos (Real.exp_pos _) hαs
    apply (mul_le_mul_iff_right₀ hc).1
    change (D*α^s)*L ≤ (D*α^s)*m
    rwa [hL]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem centered_packet_gain_of_local_energy {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ ε η : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < η ∧ 0 < N0 ∧
    ∀ n : ℕ, N0 ≤ n+2 →
      let Δ := 1/(2:ℝ)^n
      let D := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
      let L := fun s : ℝ => Real.exp ((s-ε)*((n+2:ℕ):ℝ)*Real.log 2)
      let U := fun s : ℝ => Real.exp ((s+ε)*((n+2:ℕ):ℝ)*Real.log 2)
      ∀ (s t KI KP ρ c b : ℝ) (Y : Finset ℝ)
        (P A : ℝ → Finset (Space 2)) (a : ℝ → ℝ)
        (S : Finset (Space 2)) (T : Space 2 → Finset (Space 2)),
      κ ≤ s → s ≤ 1-8*κ → s < t → 0 ≤ KI → 0 ≤ KP → 0 < ρ → |c| ≤ 1 →
      Y.Nonempty → (∀ y ∈ Y, |y| ≤ 1) → 2 ≤ D →
      projectedSubsetSampleConstant n s t KI KP ρ ≤ D →
      (∀ y ∈ Y, (P y).Nonempty ∧ A y ⊆ P y ∧ A y ⊆ S ∧
        ρ*((P y).card:ℝ) ≤ ((A y).card:ℝ) ∧
        (∀ p ∈ P y, |p 0-y| ≤ Δ ∧ |p 1-a y| ≤ Δ) ∧
        planarProjectionEnergy n s c ((P y).image (localPacketPoint Δ y (a y))) ≤
          2*projectionEnergyBudget n s t KI KP*((P y).card:ℝ)^2) →
      (∀ p ∈ S, FiniteSeparatedAt (Δ^2) (T p) ∧
        NormalizedFiniteBallBound (Δ^2) s (D/Δ^s) (T p) ∧
        L s ≤ ((T p).card:ℝ) ∧ ((T p).card:ℝ) ≤ U s ∧
        ∀ l ∈ T p, |l 0| ≤ 1 ∧ |l 0+c| ≤ Δ ∧ |l 1-b| ≤ Δ ∧ TubeIncident (Δ^2) p l) →
      (∀ u r : ℝ, Δ/4 ≤ r → r ≤ 1 → scalarBallMass Y u r ≤ D*r^(2*κ)*(Y.card:ℝ)) →
      Real.exp ((2*s+η)*((n+2:ℕ):ℝ)*Real.log 2) ≤ ((S.biUnion T).card:ℝ) := by
  obtain ⟨ε,η,N0,hε,hη,hN0,hmain⟩ := centered_packet_product_power hκ hκ1
  refine ⟨ε,η,N0,hε,hη,hN0,?_⟩
  intro n hn
  dsimp only
  intro s t KI KP ρ c b Y P A a S T hs hs1 hst hKI hKP hρ hc hY hYbound hD2 hbudget hdata hT hYball
  let Δ := 1/(2:ℝ)^n
  let α := (1/2:ℝ)^(n+2)
  let D := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let NP := Nat.ceil (α^(-s))
  have hscale : Δ = 4*α := by
    dsimp [Δ,α]
    rw [pow_add]
    norm_num
    rw [div_pow,one_pow]
    ring
  have hαeq : Δ/4 = α := by rw [hscale]; ring
  have hscale' : 1/(2:ℝ)^n = 4*(1/2:ℝ)^(n+2) := hscale
  have hs0 : 0 ≤ s := hκ.le.trans hs
  obtain ⟨R,hR⟩ := directed_sampled_packet_rows n (c := c) (b := b) hs0 hst hKI hKP hρ hc
    (zero_le_two.trans hD2) hbudget Y P A a S hdata
  obtain ⟨hNPup,hsize⟩ := sampled_row_cardinality_bounds (n+2) hs0 hD2
  have hNP : 0 < NP := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by dsimp [α]; positivity) _)
  have hrows : ∀ y ∈ Y, |y| ≤ 1 ∧ FiniteSeparatedAt (4*α) (R y) ∧
      NormalizedFiniteBallBound (4*α) s D (R y) ∧
      Real.exp ((s-ε)*((n+2:ℕ):ℝ)*Real.log 2) ≤ ((R y).card:ℝ) ∧
      (R y).card ≤ NP ∧ ∀ x ∈ R y, x 0 = y := by
    intro y hy
    obtain ⟨_,hsep,hreg,hlow,hup,hrep⟩ := hR y hy
    have hlow' : 1 ≤ D*α^s*((R y).card:ℝ) := by
      change 1 ≤ D*(Δ/4)^s*((R y).card:ℝ) at hlow
      rwa [hαeq] at hlow
    have hlo := hsize ((R y).card:ℝ) hlow'
    refine ⟨hYbound y hy,?_,?_,hlo,?_,?_⟩
    · simpa only [← hscale] using hsep
    · simpa only [← hscale] using hreg
    · simpa only [NP,← hαeq] using hup
    · exact fun x hx => (hrep x hx).1
  have hrep : ∀ y ∈ Y, ∀ x ∈ R y, ∃ p ∈ S,
      p 1+c*p 0-b = (4*α)*x 1 ∧ |p 0-y| ≤ 4*α := by
    intro y hy x hx
    obtain ⟨hx0,p,hp,hp1,hp0⟩ := (hR y hy).2.2.2.2.2 x hx
    rw [hx0] at hp0
    exact ⟨p,hp,by simpa only [← hscale] using hp1,by simpa only [← hscale] using hp0⟩
  apply hmain (n+2) hn s c b Y R S T NP hs hs1 hY hNP hNPup hrows hrep
  · simpa only [← hscale'] using hT
  · intro u r hr hr1
    apply hYball u r ?_ hr1
    change Δ/4 ≤ r
    rwa [hαeq]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem centered_packet_gain_from_local_pencils {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ ε η : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < η ∧ 0 < N0 ∧
    ∀ n : ℕ, N0 ≤ n+2 →
      let Δ := 1/(2:ℝ)^n
      let D := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
      let L := fun s : ℝ => Real.exp ((s-ε)*((n+2:ℕ):ℝ)*Real.log 2)
      let U := fun s : ℝ => Real.exp ((s+ε)*((n+2:ℕ):ℝ)*Real.log 2)
      ∀ (s t KI KP ρ c b : ℝ) (Y : Finset ℝ)
        (P A : ℝ → Finset (Space 2)) (a : ℝ → ℝ)
        (T : ℝ → Space 2 → Finset (Space 2)) (G : Finset (Space 2)),
      κ ≤ s → s ≤ 1-8*κ → s < t → 0 ≤ KI → 0 ≤ KP → 0 < ρ → |c| ≤ 1 →
      Y.Nonempty → (∀ y ∈ Y, |y| ≤ 1) → 2 ≤ D →
      projectedSubsetSampleConstant n s t KI KP ρ ≤ D →
      (∀ y ∈ Y, (P y).Nonempty ∧ A y ⊆ P y ∧
        ρ*((P y).card:ℝ) ≤ ((A y).card:ℝ) ∧
        (∀ p ∈ P y, |p 0-y| ≤ Δ ∧ |p 1-a y| ≤ Δ) ∧
        planarProjectionEnergy n s c ((P y).image (localPacketPoint Δ y (a y))) ≤
          2*projectionEnergyBudget n s t KI KP*((P y).card:ℝ)^2) →
      (∀ y ∈ Y, ∀ p ∈ A y, T y p ⊆ G ∧ FiniteSeparatedAt (Δ^2) (T y p) ∧
        NormalizedFiniteBallBound (Δ^2) s (D/Δ^s) (T y p) ∧
        L s ≤ ((T y p).card:ℝ) ∧ ((T y p).card:ℝ) ≤ U s ∧
        ∀ l ∈ T y p, |l 0| ≤ 1 ∧ |l 0+c| ≤ Δ ∧ |l 1-b| ≤ Δ ∧ TubeIncident (Δ^2) p l) →
      (∀ u r : ℝ, Δ/4 ≤ r → r ≤ 1 → scalarBallMass Y u r ≤ D*r^(2*κ)*(Y.card:ℝ)) →
      Real.exp ((2*s+η)*((n+2:ℕ):ℝ)*Real.log 2) ≤ (G.card:ℝ) := by
  obtain ⟨ε,η,N0,hε,hη,hN0,hmain⟩ := centered_packet_gain_of_local_energy hκ hκ1
  refine ⟨ε,η,N0,hε,hη,hN0,?_⟩
  intro n hn
  dsimp only
  intro s t KI KP ρ c b Y P A a T G hs hs1 hst hKI hKP hρ hc hY hYbound hD hbudget hdata hT hYball
  let S := Y.biUnion A
  have hrep (p : Space 2) (hp : p ∈ S) : ∃ y ∈ Y, p ∈ A y := Finset.mem_biUnion.mp hp
  let V := fun p => if hp : p ∈ S then T (Classical.choose (hrep p hp)) p else ∅
  have hV (p : Space 2) (hp : p ∈ S) := by
    have hw := Classical.choose_spec (hrep p hp)
    have ht := hT (Classical.choose (hrep p hp)) hw.1 p hw.2
    have he : V p = T (Classical.choose (hrep p hp)) p := dif_pos hp
    rw [← he] at ht
    exact ht
  have hgain := hmain n hn s t KI KP ρ c b Y P A a S V hs hs1 hst hKI hKP hρ hc hY hYbound hD hbudget
    (by
      intro y hy
      obtain ⟨hp,hap,hsize,hcell,henergy⟩ := hdata y hy
      exact ⟨hp,hap,Finset.subset_biUnion_of_mem A hy,hsize,hcell,henergy⟩)
    (fun p hp => (hV p hp).2) hYball
  have hcover : S.biUnion V ⊆ G := by
    intro l hl
    obtain ⟨p,hp,hl⟩ := Finset.mem_biUnion.mp hl
    exact (hV p hp).1 hl
  exact hgain.trans (Nat.cast_le.mpr (Finset.card_le_card hcover))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped BigOperators
theorem coarse_packet_gain {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ ε η : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < η ∧ 0 < N0 ∧
    ∀ n : ℕ, N0 ≤ n+2 →
      let Δ := 1/(2:ℝ)^n
      let D := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
      let Lo := fun s : ℝ => Real.exp ((s-ε)*((n+2:ℕ):ℝ)*Real.log 2)
      let Up := fun s : ℝ => Real.exp ((s+ε)*((n+2:ℕ):ℝ)*Real.log 2)
      ∀ (s t K KP KF m M mF MF L J B R : ℝ) (C : Finset (Space 2))
        (T P : Space 2 → Finset (Space 2))
        (V : Space 2 → Space 2 → Finset (Space 2)) (q : Space 2 → Space 2 → Space 2)
        (G : Space 2 → Finset (Space 2)),
      κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 →
      1 ≤ K → 1 ≤ KP → 1 ≤ KF → 0 < m → 0 < L → 0 < mF → 0 < MF →
      0 < J → 0 < B → 1 ≤ R → C.Nonempty → InBoundedLineChart C →
      FiniteSeparatedAt (1/(2:ℝ)^(n+3)) C →
      NormalizedFiniteBallBound (1/(2:ℝ)^(n+3)) t K C →
      (∀ x ∈ C, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ M ∧
        InBoundedLineChart (T x) ∧ FiniteSeparatedAt (1/(2:ℝ)^(n+3)) (T x) ∧
        NormalizedFiniteBallBound (1/(2:ℝ)^(n+3)) s K (T x) ∧
        ∀ a ∈ T x, TubeIncident (1/(2:ℝ)^(n+3)) x a) →
      ((C.biUnion T).card:ℝ) ≤ L →
      (∀ x ∈ C, (P x).Nonempty ∧
        (∀ p ∈ P x, |p 0-x 0| ≤ Δ ∧ |p 1-x 1| ≤ Δ) ∧
        NormalizedFiniteBallBound Δ t KP ((P x).image (localPacketPoint Δ (x 0) (x 1)))) →
      (∀ x ∈ C, ∀ p ∈ P x, mF ≤ ((V x p).card:ℝ) ∧ ((V x p).card:ℝ) ≤ MF ∧
        FiniteSeparatedAt (Δ^2) (V x p) ∧ NormalizedFiniteBallBound (Δ^2) s KF (V x p) ∧
        ∀ l ∈ V x p, |l 0| ≤ 1 ∧ TubeIncident (Δ^2) p l) →
      (∀ x ∈ C, ∀ p ∈ P x, ∀ l ∈ V x p, dist l (q x l) ≤ Δ) →
      (∀ x ∈ C, ∀ a ∈ T x,
        ((∑ p ∈ P x, (V x p).card):ℝ) ≤ 2*J*B*(coarsePencilWeight (P x) (V x) (q x) a:ℝ)) →
      (∀ x ∈ C, ∀ p ∈ P x, ∀ l ∈ V x p, l ∈ G (q x l)) →
      4*pencilEnergyCutoff (n+3) s t (50*K) M (m/50) C*
        (4*L/((m/50)*(C.card:ℝ)))^2*(2:ℝ)^(t-s) ≤ R →
      100*R ≤ D → 2 ≤ D →
      Lo s ≤ mF/(4*J*B) → KF*Δ^s*MF ≤ Up s → KF*(4*J*B*MF/mF) ≤ D/Δ^s →
      projectedSubsetSampleConstant n s t (25*K*(4:ℝ)^s) KP
        (mF/(4*J*B*(KF*Δ^s*MF))) ≤ D →
      ∃ a ∈ C.biUnion T,
        Real.exp ((2*s+η)*((n+2:ℕ):ℝ)*Real.log 2) ≤ ((G a).card:ℝ) := by
  obtain ⟨ε,η,N0,hε,hη,hN0,hmain⟩ := centered_packet_gain_from_local_pencils hκ hκ1
  refine ⟨ε,η,N0,hε,hη,hN0,?_⟩
  intro n hn
  dsimp only
  intro s t K KP KF m M mF MF L J B R C T P V q G
    hs hs1 hgap ht hK hKP hKF hm hL hmF hMF hJ hB hR hC hCchart hCsep hCball
    hT hunion hP hV hnear hweight hG hfiber hrow hD hlo hup hreg hsample
  let Δ := 1/(2:ℝ)^n
  let D := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let Q := fun x => (P x).image (localPacketPoint Δ (x 0) (x 1))
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ1 : Δ ≤ 1 := (div_le_one (by positivity : (0:ℝ) < 2^n)).2
    (one_le_pow₀ (by norm_num))
  have hδΔ : Δ^2 ≤ Δ := by nlinarith only [hΔ,hΔ1]
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hst : s < t := by linarith only [hκ,hgap]
  obtain ⟨a,ha,Y,hY,_,hYball,c,hc⟩ := good_coarse_rows n hs0 hst
    (show 2*κ ≤ 1 by linarith only [hs,hs1]) hgap hK hKP hm hL hR
    C T Q hC hCchart hCsep hCball hT (by
      intro x hx
      exact ⟨(hP x hx).1.image _,localPacketPoint_chart hΔ (P x) (hP x hx).2.1,(hP x hx).2.2⟩)
    hunion hfiber
  have chooseA (x : Space 2) (hx : x ∈ C ∧ a ∈ T x) :=
    quantitative_packet_points (pow_pos hΔ 2) hΔ hδΔ hs0 hKF hmF hMF hJ hB
      (P x) (V x) (hP x hx.1).1 (q x) a (hnear x hx.1) (hV x hx.1) (hweight x hx.1 a hx.2)
  let A := fun x => if hx : x ∈ C ∧ a ∈ T x then Classical.choose (chooseA x hx) else ∅
  have hA (x : Space 2) (hx : x ∈ C ∧ a ∈ T x) := by
    have hh := Classical.choose_spec (chooseA x hx)
    have he : A x = Classical.choose (chooseA x hx) := dif_pos hx
    rw [← he] at hh
    exact hh
  have ha0 : |a 0| ≤ 1 := by
    obtain ⟨x,hx,hax⟩ := Finset.mem_biUnion.mp ha
    exact ((hT x hx).2.2.1 a hax).1
  refine ⟨a,ha,?_⟩
  apply hmain n hn s t (25*K*(4:ℝ)^s) KP (mF/(4*J*B*(KF*Δ^s*MF)))
    (-a 0) (a 1) Y (fun y => P (c y)) (fun y => A (c y)) (fun y => c y 1)
    (fun y p => (V (c y) p).filter fun l => q (c y) l = a) (G a)
    hs hs1 hst (by positivity) (zero_le_one.trans hKP) (by positivity)
    (by simpa only [abs_neg] using ha0) hY (fun y hy => (hc y hy).2.2.1) hD hsample
  · intro y hy
    have hcy := hc y hy
    have hh := hA (c y) ⟨hcy.1,hcy.2.2.2.1⟩
    refine ⟨(hP (c y) hcy.1).1,hh.1,hh.2.2.1,?_,?_⟩
    · intro p hp
      simpa only [hcy.2.1] using (hP (c y) hcy.1).2.1 p hp
    · have he := hcy.2.2.2.2
      dsimp only [Q] at he
      rw [Finset.card_image_of_injective _ (localPacketPoint_injective hΔ _ _)] at he
      simpa only [hcy.2.1] using he
  · intro y hy p hp
    have hcy := hc y hy
    have hh := hA (c y) ⟨hcy.1,hcy.2.2.2.1⟩
    obtain ⟨_,hlo',hup',hsep',hball',hinc'⟩ := hh.2.2.2 p hp
    refine ⟨?_,hsep',?_,hlo.trans hlo',hup'.trans hup,?_⟩
    · intro l hl
      obtain ⟨hlV,hlq⟩ := Finset.mem_filter.mp hl
      simpa only [hlq] using hG (c y) hcy.1 p (hh.1 hp) l hlV
    · intro z r hr hr1
      exact (hball' z r hr hr1).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hreg (Real.rpow_nonneg ((pow_nonneg hΔ.le 2).trans hr) _))
        (Nat.cast_nonneg _))
    · intro l hl
      simpa only [sub_eq_add_neg] using hinc' l hl
  · intro u r hr hr1
    have hscale : 1/(2:ℝ)^(n+3) = Δ/8 := by
      dsimp [Δ]
      rw [pow_add]
      norm_num
      ring
    have hr' : 1/(2:ℝ)^(n+3) ≤ r := by rw [hscale]; linarith only [hr,hΔ]
    exact (hYball u r hr' hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hrow (Real.rpow_nonneg (le_trans (by positivity : 0 ≤ (1/(2:ℝ)^n)/4) hr) _))
      (Nat.cast_nonneg _))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem dyadic_quadratic_loss {η C : ℝ} (hη : 0 < η) (hC : 0 ≤ C) :
    ∃ N0 : ℕ, 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      C*((N:ℝ)+1)^2 ≤ Real.exp (η*(N:ℝ)*Real.log 2) := by
  let a := η*Real.log 2
  have ha : 0 < a := mul_pos hη (Real.log_pos (by norm_num))
  obtain ⟨N0,hN0⟩ := exists_nat_gt (max 1 (24*C/a^3))
  have hN01 : (1:ℝ) ≤ N0 := (le_max_left _ _).trans hN0.le
  refine ⟨N0,by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN01),?_⟩
  intro N hN
  have hNN : (N0:ℝ) ≤ N := Nat.cast_le.mpr hN
  have hN1 : (1:ℝ) ≤ N := hN01.trans hNN
  have hscale : 24*C ≤ a^3*(N:ℝ) := by
    have hh := (le_max_right _ _).trans (hN0.le.trans hNN)
    have he := (div_le_iff₀ (pow_pos ha 3)).1 hh
    nlinarith only [he]
  have hsize : ((N:ℝ)+1)^2 ≤ (2*(N:ℝ))^2 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hN1]) 2
  have hcub := mul_le_mul_of_nonneg_right hscale (sq_nonneg (N:ℝ))
  calc
    _ ≤ C*(2*(N:ℝ))^2 := mul_le_mul_of_nonneg_left hsize hC
    _ ≤ (a*(N:ℝ))^3/6 := by nlinarith only [hcub]
    _ ≤ Real.exp (a*(N:ℝ)) := by
      simpa only [Nat.factorial_succ,Nat.factorial_zero,Nat.reduceAdd,Nat.reduceMul,
        Nat.cast_ofNat] using Real.pow_div_factorial_le_exp (a*(N:ℝ))
          (by positivity : 0 ≤ a*(N:ℝ)) 3
    _ = _ := by congr 1; dsimp [a]; ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem planarCriticalConstant_upper (N : ℕ) {t : ℝ} (ht : t ≤ 2) :
    planarCriticalConstant N t ≤ 21*((N:ℝ)+1) := by
  have h2 : (2:ℝ)^t ≤ 4 := by
    calc
      _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht
      _ = 4 := by norm_num
  unfold planarCriticalConstant
  calc
    _ ≤ 1+4*(1+(N:ℝ)*4) := by gcongr
    _ ≤ _ := by have := Nat.cast_nonneg (α := ℝ) N; linarith
theorem regular_fiber_constant_eq (N : ℕ) (s t K M m L : ℝ)
    (P : Finset (Space 2)) (hm : m ≠ 0) (hP : (P.card:ℝ) ≠ 0) :
    4*pencilEnergyCutoff N s t K M m P*(4*L/(m*(P.card:ℝ)))^2*(2:ℝ)^(t-s) =
      1024*(K*(80*(1/(2:ℝ)^N))^s*M)^2*(L/m^2)^2*
        (1+2*K*planarCriticalConstant N t)*(1+K*planarPotentialConstant s t)*
        (2:ℝ)^(t-s) := by
  unfold pencilEnergyCutoff pencilEnergyBudget pencilMomentBudget
  field_simp
  ring
theorem regular_fiber_constant_upper (N : ℕ) {κ s t K M m L D : ℝ}
    (hκ : 0 < κ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : t ≤ 2) (hgap : κ ≤ t-s)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hm : 0 < m) (hL : 0 ≤ L)
    (hD : 1 ≤ D) (hKD : K ≤ D)
    (hMD : M ≤ D/(1/(2:ℝ)^N)^s)
    (hmD : 1/(D*(1/(2:ℝ)^N)^s) ≤ m)
    (hLD : L ≤ D/((1/(2:ℝ)^N)^s)^2)
    (P : Finset (Space 2)) (hP : P.Nonempty) :
    4*pencilEnergyCutoff N s t K M m P*(4*L/(m*(P.card:ℝ)))^2*(2:ℝ)^(t-s) ≤
      (1127219200*(1+projectionGapConstant κ))*((N:ℝ)+1)*D^12 := by
  have hst : s < t := by linarith only [hκ,hgap]
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hδ : 0 < 1/(2:ℝ)^N := by positivity
  have hδs : 0 < (1/(2:ℝ)^N)^s := Real.rpow_pos_of_pos hδ _
  have h80 : (80:ℝ)^s ≤ 80 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 80) hs1
  have hA : K*(80*(1/(2:ℝ)^N))^s*M ≤ 80*D^2 := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 80) hδ.le]
    calc
      _ ≤ D*(80*(1/(2:ℝ)^N)^s)*(D/(1/(2:ℝ)^N)^s) := by gcongr
      _ = _ := by field_simp
  have hB : L/m^2 ≤ D^3 := by
    calc
      _ ≤ (D/((1/(2:ℝ)^N)^s)^2)/(1/(D*(1/(2:ℝ)^N)^s))^2 := by
        gcongr
      _ = _ := by field_simp
  have hcrit0 : 0 ≤ planarCriticalConstant N t := by
    unfold planarCriticalConstant
    positivity
  have hpot0 : 0 ≤ planarPotentialConstant s t := (planarPotentialConstant_pos hst).le
  have hcrit : 1+2*K*planarCriticalConstant N t ≤ 43*D*((N:ℝ)+1) := by
    calc
      _ ≤ 1+2*D*(21*((N:ℝ)+1)) := by
        gcongr
        exact planarCriticalConstant_upper N ht
      _ ≤ _ := by
        have hh : 1 ≤ D*((N:ℝ)+1) := by
          calc
            1 ≤ D := hD
            _ ≤ D*((N:ℝ)+1) := by nlinarith only [mul_nonneg hD0.le (Nat.cast_nonneg (α := ℝ) N)]
        nlinarith only [hh]
  have hH : 0 < projectionGapConstant κ := projectionGapConstant_pos hκ
  have hpot : 1+K*planarPotentialConstant s t ≤ (1+projectionGapConstant κ)*D := by
    calc
      _ ≤ 1+D*projectionGapConstant κ := by
        gcongr
        exact planarPotentialConstant_gap hκ hs1 hgap
      _ ≤ _ := by nlinarith only [hD]
  have h2 : (2:ℝ)^(t-s) ≤ 4 := by
    calc
      _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith only [ht,hs])
      _ = 4 := by norm_num
  rw [regular_fiber_constant_eq N s t K M m L P (ne_of_gt hm)
    (ne_of_gt (Nat.cast_pos.mpr hP.card_pos))]
  calc
    _ ≤ 1024*(80*D^2)^2*(D^3)^2*(43*D*((N:ℝ)+1))*
        ((1+projectionGapConstant κ)*D)*4 := by
      gcongr
    _ = _ := by ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem packet_parameter_bounds {Δ s E KF J B m M : ℝ}
    (hΔ : 0 < Δ) (hE : 1 ≤ E) (hKF : 1 ≤ KF) (hKFup : KF ≤ E)
    (hJ : 0 < J) (hJup : J ≤ E) (hB : 0 < B) (hBup : B ≤ E/Δ^s)
    (hm : 1/(E*(Δ^s)^2) ≤ m) (hM : 0 < M) (hMup : M ≤ E/(Δ^s)^2) :
    1/(4*E^3*Δ^s) ≤ m/(4*J*B) ∧
    KF*Δ^s*M ≤ E^2/Δ^s ∧
    KF*(4*J*B*M/m) ≤ 4*E^5/Δ^s ∧
    1/(4*E^5) ≤ m/(4*J*B*(KF*Δ^s*M)) := by
  have hE0 : 0 < E := zero_lt_one.trans_le hE
  have hpow : 0 < Δ^s := Real.rpow_pos_of_pos hΔ _
  have hm0 : 0 < m := (by positivity : 0 < 1/(E*(Δ^s)^2)).trans_le hm
  have hKF0 : 0 < KF := zero_lt_one.trans_le hKF
  constructor
  · calc
      _ = (1/(E*(Δ^s)^2))/(4*E*(E/Δ^s)) := by field_simp
      _ ≤ _ := by gcongr
  constructor
  · calc
      _ ≤ E*Δ^s*(E/(Δ^s)^2) := by gcongr
      _ = _ := by field_simp
  constructor
  · calc
      _ ≤ E*(4*E*(E/Δ^s)*(E/(Δ^s)^2)/(1/(E*(Δ^s)^2))) := by gcongr
      _ = _ := by field_simp
  · calc
      _ = (1/(E*(Δ^s)^2))/(4*E*(E/Δ^s)*(E*Δ^s*(E/(Δ^s)^2))) := by
        field_simp
      _ ≤ _ := by gcongr
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem packet_sampling_budget (N : ℕ) {κ s t E K KP KF J B m M : ℝ}
    (hκ : 0 < κ) (hs : s ≤ 1) (hgap : κ ≤ t-s)
    (hE : 1 ≤ E) (hK : 0 ≤ K) (hKup : K ≤ E) (hKP : 0 ≤ KP) (hKPup : KP ≤ E)
    (hKF : 1 ≤ KF) (hKFup : KF ≤ E) (hJ : 0 < J) (hJup : J ≤ E)
    (hB : 0 < B) (hBup : B ≤ E/(1/(2:ℝ)^N)^s)
    (hm : 1/(E*((1/(2:ℝ)^N)^s)^2) ≤ m)
    (hM : 0 < M) (hMup : M ≤ E/((1/(2:ℝ)^N)^s)^2) :
    projectedSubsetSampleConstant N s t (25*K*(4:ℝ)^s) KP
      (m/(4*J*B*(KF*(1/(2:ℝ)^N)^s*M))) ≤
        ((100:ℝ)^8*(512*(64*Real.exp 1*(1+32*projectionGapConstant κ)+100)^2))*
          ((N:ℝ)+1)^2*E^40 := by
  have hE0 : 0 < E := zero_lt_one.trans_le hE
  have hE5 : E ≤ E^5 := by simpa only [pow_one] using pow_le_pow_right₀ hE (by norm_num : 1 ≤ 5)
  have hE51 : 1 ≤ E^5 := one_le_pow₀ hE
  have hδ : 0 < 1/(2:ℝ)^N := by positivity
  have hδs : 0 < (1/(2:ℝ)^N)^s := Real.rpow_pos_of_pos hδ _
  have hm0 : 0 < m := (by positivity : 0 < 1/(E*((1/(2:ℝ)^N)^s)^2)).trans_le hm
  have h4 : (4:ℝ)^s ≤ 4 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 4) hs
  have hKI : 25*K*(4:ℝ)^s ≤ 100*E^5 := by
    calc
      _ ≤ 25*E*4 := by gcongr
      _ ≤ _ := by nlinarith only [hE5]
  have hKPI : KP ≤ 100*E^5 := by
    have hh : E^5 ≤ 100*E^5 := by nlinarith only [hE51]
    exact hKPup.trans (hE5.trans hh)
  have hρ := (packet_parameter_bounds hδ hE hKF hKFup hJ hJup hB hBup hm hM hMup).2.2.2
  have hρ' : 1/(100*E^5) ≤ m/(4*J*B*(KF*(1/(2:ℝ)^N)^s*M)) := by
    apply le_trans _ hρ
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by nlinarith only [hE51] : 4*E^5 ≤ 100*E^5)
  have hst : s < t := by linarith only [hκ,hgap]
  have hH := projectionGapConstant_pos hκ
  have hb := projectedSubsetSampleConstant_upper N hst hs (by positivity) hKP
    (show 1 ≤ 100*E^5 by nlinarith only [hE51]) hKI hKPI
    (by positivity : 0 < m/(4*J*B*(KF*(1/(2:ℝ)^N)^s*M))) hρ' hH.le
    (planarPotentialConstant_gap hκ hs hgap)
  convert hb using 1 <;> (first | rfl | ring)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem packet_polynomial_loss {θ C : ℝ} (hθ : 0 < θ) (hC : 0 ≤ C) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      let E := Real.exp (ε*(N:ℝ)*Real.log 2)
      let D := Real.exp (θ*(N:ℝ)*Real.log 2)
      1 ≤ E ∧ 100 ≤ D ∧ 16*E^5 ≤ D ∧ C*((N:ℝ)+1)^2*E^48 ≤ D := by
  let A := 100+16+C
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨N0,hN0,hpoly⟩ := dyadic_quadratic_loss (by positivity : 0 < θ/2) hA
  refine ⟨θ/96,N0,by positivity,hN0,?_⟩
  intro N hN
  dsimp only
  let E := Real.exp ((θ/96)*(N:ℝ)*Real.log 2)
  let D := Real.exp (θ*(N:ℝ)*Real.log 2)
  have hE : 1 ≤ E := Real.one_le_exp_iff.mpr (by positivity)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hpoly1 : (1:ℝ) ≤ ((N:ℝ)+1)^2 := by
    have hh : (1:ℝ) ≤ (N:ℝ)+1 := by
      have := Nat.cast_nonneg (α := ℝ) N
      linarith
    exact one_le_pow₀ hh
  have hE48 : E^48 = Real.exp ((θ/2)*(N:ℝ)*Real.log 2) := by
    dsimp [E]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hcost : A*((N:ℝ)+1)^2*E^48 ≤ D := by
    calc
      _ ≤ Real.exp ((θ/2)*(N:ℝ)*Real.log 2)*E^48 :=
        mul_le_mul_of_nonneg_right (hpoly N hN) (pow_nonneg hE0 _)
      _ = D := by rw [hE48,← Real.exp_add]; congr 1; ring
  have h48 : (1:ℝ) ≤ E^48 := one_le_pow₀ hE
  have h5 : E^5 ≤ E^48 := pow_le_pow_right₀ hE (by norm_num)
  refine ⟨hE,?_,?_,?_⟩
  · apply le_trans _ hcost
    calc
      (100:ℝ) ≤ A := by dsimp [A]; linarith only [hC]
      _ ≤ A*((N:ℝ)+1)^2 := le_mul_of_one_le_right hA hpoly1
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg hA (sq_nonneg _)) h48
  · apply le_trans _ hcost
    calc
      16*E^5 ≤ 16*E^48 := mul_le_mul_of_nonneg_left h5 (by norm_num)
      _ ≤ A*E^48 := mul_le_mul_of_nonneg_right (by dsimp [A]; linarith only [hC]) (pow_nonneg hE0 _)
      _ ≤ _ := by
        have hh := le_mul_of_one_le_right hA hpoly1
        exact mul_le_mul_of_nonneg_right hh (pow_nonneg hE0 _)
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith : C ≤ A) (sq_nonneg _))
      (pow_nonneg hE0 _)).trans hcost
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem shifted_packet_powers (N : ℕ) (s ε : ℝ) :
    Real.exp ((s-ε)*((N+2:ℕ):ℝ)*Real.log 2) =
      (4:ℝ)^s/(Real.exp (ε*((N+2:ℕ):ℝ)*Real.log 2)*(1/(2:ℝ)^N)^s) ∧
    Real.exp ((s+ε)*((N+2:ℕ):ℝ)*Real.log 2) =
      (4:ℝ)^s*Real.exp (ε*((N+2:ℕ):ℝ)*Real.log 2)/(1/(2:ℝ)^N)^s := by
  have hpow : (1/(2:ℝ)^N)^s = Real.exp (-s*(N:ℝ)*Real.log 2) := by
    simpa only [div_pow,one_pow] using half_power_rpow_exp N s
  have h4 : (4:ℝ)^s = Real.exp (2*s*Real.log 2) := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.rpow_def_of_pos (by positivity),Real.log_pow]
    congr 1
    ring
  rw [hpow,h4]
  constructor
  · rw [← Real.exp_add,← Real.exp_sub]
    congr 1
    push_cast
    ring
  · rw [← Real.exp_add,← Real.exp_sub]
    congr 1
    push_cast
    ring
theorem packet_cardinality_scales (N : ℕ) {s ε E KF J B m M : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hE : 1 ≤ E) (hKF : 1 ≤ KF) (hKFup : KF ≤ E)
    (hJ : 0 < J) (hJup : J ≤ E) (hB : 0 < B) (hBup : B ≤ E/(1/(2:ℝ)^N)^s)
    (hm : 1/(E*((1/(2:ℝ)^N)^s)^2) ≤ m)
    (hM : 0 < M) (hMup : M ≤ E/((1/(2:ℝ)^N)^s)^2)
    (hloss : 16*E^5 ≤ Real.exp (ε*((N+2:ℕ):ℝ)*Real.log 2)) :
    Real.exp ((s-ε)*((N+2:ℕ):ℝ)*Real.log 2) ≤ m/(4*J*B) ∧
    KF*(1/(2:ℝ)^N)^s*M ≤ Real.exp ((s+ε)*((N+2:ℕ):ℝ)*Real.log 2) ∧
    KF*(4*J*B*M/m) ≤ Real.exp (ε*((N+2:ℕ):ℝ)*Real.log 2)/(1/(2:ℝ)^N)^s := by
  have hδ : 0 < 1/(2:ℝ)^N := by positivity
  have hδs : 0 < (1/(2:ℝ)^N)^s := Real.rpow_pos_of_pos hδ _
  have hE0 : 0 < E := zero_lt_one.trans_le hE
  have hE3 : E^3 ≤ E^5 := pow_le_pow_right₀ hE (by norm_num)
  have hE2 : E^2 ≤ E^5 := pow_le_pow_right₀ hE (by norm_num)
  have h4up : (4:ℝ)^s ≤ 4 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 4) hs1
  have h4lo : (1:ℝ) ≤ 4^s := Real.one_le_rpow (by norm_num) hs
  obtain ⟨hlo,hup,hreg,_⟩ := packet_parameter_bounds hδ hE hKF hKFup hJ hJup hB hBup hm hM hMup
  obtain ⟨hshiftlo,hshiftup⟩ := shifted_packet_powers N s ε
  refine ⟨?_,?_,?_⟩
  · rw [hshiftlo]
    apply le_trans _ hlo
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hL : 16*E^3 ≤ Real.exp (ε*((N+2:ℕ):ℝ)*Real.log 2) :=
      (mul_le_mul_of_nonneg_left hE3 (by norm_num)).trans hloss
    have hh := mul_le_mul_of_nonneg_left h4up (show 0 ≤ 4*E^3 by positivity)
    have hh' : (4:ℝ)^s*(4*E^3) ≤ Real.exp (ε*((N+2:ℕ):ℝ)*Real.log 2) := by
      nlinarith only [hh,hL]
    nlinarith only [mul_le_mul_of_nonneg_right hh' hδs.le]
  · apply hup.trans
    rw [hshiftup]
    apply div_le_div_of_nonneg_right _ hδs.le
    have hD : E^2 ≤ Real.exp (ε*((N+2:ℕ):ℝ)*Real.log 2) := by
      have hh : E^5 ≤ 16*E^5 := by nlinarith only [pow_nonneg hE0.le 5]
      exact hE2.trans (hh.trans hloss)
    exact hD.trans (le_mul_of_one_le_left (Real.exp_pos _).le h4lo)
  · exact hreg.trans (div_le_div_of_nonneg_right
      ((show 4*E^5 ≤ 16*E^5 by nlinarith only [pow_nonneg hE0.le 5]).trans hloss) hδs.le)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem coarse_packet_parameters {κ θ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < N0 ∧ ∀ n : ℕ, N0 ≤ n+2 →
      let Δ := 1/(2:ℝ)^n
      let δ := 1/(2:ℝ)^(n+3)
      let E := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
      let D := Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2)
      1 ≤ E ∧ 100 ≤ D ∧ ∀ s t K KP KF m M mF MF L J B : ℝ,
      0 ≤ s → s ≤ 1 → t ≤ 2 → κ ≤ t-s → 1 ≤ K → K ≤ E → 0 ≤ KP → KP ≤ E →
      1 ≤ KF → KF ≤ E → 0 < m → 0 ≤ M → M ≤ E/δ^s → 1/(E*δ^s) ≤ m →
      0 ≤ L → L ≤ E/(δ^s)^2 → 0 < J → J ≤ E → 0 < B → B ≤ E/Δ^s →
      1/(E*(Δ^s)^2) ≤ mF → 0 < MF → MF ≤ E/(Δ^s)^2 →
      (∀ C : Finset (Space 2), C.Nonempty →
        4*pencilEnergyCutoff (n+3) s t (50*K) M (m/50) C*
          (4*L/((m/50)*(C.card:ℝ)))^2*(2:ℝ)^(t-s) ≤ D/100) ∧
      Real.exp ((s-θ)*((n+2:ℕ):ℝ)*Real.log 2) ≤ mF/(4*J*B) ∧
      KF*Δ^s*MF ≤ Real.exp ((s+θ)*((n+2:ℕ):ℝ)*Real.log 2) ∧
      KF*(4*J*B*MF/mF) ≤ D/Δ^s ∧
      projectedSubsetSampleConstant n s t (25*K*(4:ℝ)^s) KP
        (mF/(4*J*B*(KF*Δ^s*MF))) ≤ D := by
  let H := projectionGapConstant κ
  let CF := 2*100*1127219200*(1+H)*(50:ℝ)^12
  let CS := (100:ℝ)^8*(512*(64*Real.exp 1*(1+32*H)+100)^2)
  let A := CF+CS
  have hH : 0 < H := projectionGapConstant_pos hκ
  have hCF : 0 ≤ CF := by dsimp [CF]; positivity
  have hCS : 0 ≤ CS := by dsimp [CS]; positivity
  obtain ⟨ε,N0,hε,hN0,hcost⟩ := packet_polynomial_loss hθ (show 0 ≤ A by dsimp [A]; positivity)
  refine ⟨ε,N0,hε,hN0,?_⟩
  intro n hn
  dsimp only
  let E := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let D := Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2)
  obtain ⟨hE,hD,h16,hall⟩ := hcost (n+2) hn
  refine ⟨hE,hD,?_⟩
  intro s t K KP KF m M mF MF L J B hs hs1 ht hgap hK hKE hKP hKPE hKF hKFE hm hM hME hmE
    hL hLE hJ hJE hB hBE hmFE hMF hMFE
  have hst : s < t := by linarith only [hκ,hgap]
  have hE0 : 0 < E := Real.exp_pos _
  have hN : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hE12 : E^12 ≤ E^48 := pow_le_pow_right₀ hE (by norm_num)
  have hE40 : E^40 ≤ E^48 := pow_le_pow_right₀ hE (by norm_num)
  have hdepth : (n:ℝ)+4 ≤ 2*((n:ℝ)+3)^2 := by nlinarith only [hN]
  have hall' : A*((n:ℝ)+3)^2*E^48 ≤ D := by
    have heq : (n:ℝ)+3 = ((n+2:ℕ):ℝ)+1 := by push_cast; ring
    rw [heq]
    exact hall
  have hCFall : CF*((n:ℝ)+3)^2*E^48 ≤ D := by
    apply le_trans _ hall'
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show CF ≤ A by dsimp [A]; linarith only [hCS]) (sq_nonneg _)) (pow_nonneg hE0.le _)
  have hCSall : CS*((n:ℝ)+3)^2*E^48 ≤ D := by
    apply le_trans _ hall'
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show CS ≤ A by dsimp [A]; linarith only [hCF]) (sq_nonneg _)) (pow_nonneg hE0.le _)
  obtain ⟨hlo,hup,hreg⟩ := packet_cardinality_scales n hs hs1 hE hKF hKFE hJ hJE hB hBE hmFE hMF hMFE h16
  refine ⟨?_,hlo,hup,hreg,?_⟩
  · intro C hC
    have hδs : 0 < (1/(2:ℝ)^(n+3))^s := by positivity
    have hE50 : 1 ≤ 50*E := by linarith only [hE]
    have hM50 : M ≤ (50*E)/(1/(2:ℝ)^(n+3))^s := hME.trans
      (div_le_div_of_nonneg_right (by linarith only [hE]) hδs.le)
    have hm50 : 1/((50*E)*(1/(2:ℝ)^(n+3))^s) ≤ m/50 := by
      have hh := div_le_div_of_nonneg_right hmE (by norm_num : (0:ℝ) ≤ 50)
      convert hh using 1 <;> (first | rfl | ring)
    have hL50 : L ≤ (50*E)/((1/(2:ℝ)^(n+3))^s)^2 := hLE.trans
      (div_le_div_of_nonneg_right (by linarith only [hE]) (sq_nonneg _))
    have hf := regular_fiber_constant_upper (n+3) hκ hs hs1 ht hgap
      (show 0 ≤ 50*K by linarith only [hK]) hM (show 0 < m/50 by positivity) hL hE50
      (show 50*K ≤ 50*E by linarith only [hKE]) hM50 hm50 hL50 C hC
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 100)).2
    calc
      _ ≤ (1127219200*(1+H))*(((n+3:ℕ):ℝ)+1)*(50*E)^12*100 :=
        mul_le_mul_of_nonneg_right hf (by norm_num)
      _ = (100*1127219200*(1+H)*(50:ℝ)^12)*((n:ℝ)+4)*E^12 := by push_cast; ring
      _ ≤ (100*1127219200*(1+H)*(50:ℝ)^12)*(2*((n:ℝ)+3)^2)*E^48 := by gcongr
      _ = CF*((n:ℝ)+3)^2*E^48 := by dsimp [CF]; ring
      _ ≤ D := hCFall
  · have hb := packet_sampling_budget n hκ hs1 hgap hE (zero_le_one.trans hK) hKE hKP hKPE
      hKF hKFE hJ hJE hB hBE hmFE hMF hMFE
    apply hb.trans
    change CS*((n:ℝ)+1)^2*E^40 ≤ D
    calc
      _ ≤ CS*((n:ℝ)+3)^2*E^48 := by gcongr; linarith only [hN]
      _ ≤ D := hCSall
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped BigOperators
theorem weak_coarse_packet_gain {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ ε η : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < η ∧ 0 < N0 ∧
    ∀ n : ℕ, N0 ≤ n+2 →
      let Δ := 1/(2:ℝ)^n
      let δ := 1/(2:ℝ)^(n+3)
      let E := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
      ∀ (s t m M mF MF L J B : ℝ) (C : Finset (Space 2))
        (T P : Space 2 → Finset (Space 2))
        (V : Space 2 → Space 2 → Finset (Space 2)) (q : Space 2 → Space 2 → Space 2)
        (G : Space 2 → Finset (Space 2)),
      κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 →
      0 < m → 0 ≤ M → M ≤ E/δ^s → 1/(E*δ^s) ≤ m →
      0 < L → L ≤ E/(δ^s)^2 → 0 < J → J ≤ E → 0 < B → B ≤ E/Δ^s →
      1/(E*(Δ^s)^2) ≤ mF → 0 < MF → MF ≤ E/(Δ^s)^2 →
      C.Nonempty → InBoundedLineChart C → FiniteSeparatedAt δ C →
      NormalizedFiniteBallBound δ t E C →
      (∀ x ∈ C, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ M ∧
        InBoundedLineChart (T x) ∧ FiniteSeparatedAt δ (T x) ∧
        NormalizedFiniteBallBound δ s E (T x) ∧ ∀ a ∈ T x, TubeIncident δ x a) →
      ((C.biUnion T).card:ℝ) ≤ L →
      (∀ x ∈ C, (P x).Nonempty ∧
        (∀ p ∈ P x, |p 0-x 0| ≤ Δ ∧ |p 1-x 1| ≤ Δ) ∧
        NormalizedFiniteBallBound Δ t E ((P x).image (localPacketPoint Δ (x 0) (x 1)))) →
      (∀ x ∈ C, ∀ p ∈ P x, mF ≤ ((V x p).card:ℝ) ∧ ((V x p).card:ℝ) ≤ MF ∧
        FiniteSeparatedAt (Δ^2) (V x p) ∧ NormalizedFiniteBallBound (Δ^2) s E (V x p) ∧
        ∀ l ∈ V x p, |l 0| ≤ 1 ∧ TubeIncident (Δ^2) p l) →
      (∀ x ∈ C, ∀ p ∈ P x, ∀ l ∈ V x p, dist l (q x l) ≤ Δ) →
      (∀ x ∈ C, ∀ a ∈ T x,
        ((∑ p ∈ P x, (V x p).card):ℝ) ≤ 2*J*B*(coarsePencilWeight (P x) (V x) (q x) a:ℝ)) →
      (∀ x ∈ C, ∀ p ∈ P x, ∀ l ∈ V x p, l ∈ G (q x l)) →
      ∃ a ∈ C.biUnion T,
        Real.exp ((2*s+η)*((n+2:ℕ):ℝ)*Real.log 2) ≤ ((G a).card:ℝ) := by
  obtain ⟨θ,η,N1,hθ,hη,hN1,hmain⟩ := coarse_packet_gain hκ hκ1
  obtain ⟨ε,N2,hε,hN2,hpar⟩ := coarse_packet_parameters hκ hθ
  refine ⟨ε,η,max N1 N2,hε,hη,lt_of_lt_of_le hN1 (le_max_left _ _),?_⟩
  intro n hn
  dsimp only
  intro s t m M mF MF L J B C T P V q G hs hs1 hgap ht hm hM hME hmE hL hLE
    hJ hJE hB hBE hmFE hMF hMFE hC hCchart hCsep hCball hT hunion hP hV hnear hweight hG
  let E := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let D := Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2)
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hsone : s ≤ 1 := by linarith only [hs1,hκ]
  have hgap' : κ ≤ t-s := by linarith only [hκ,hgap]
  obtain ⟨hE,hD,hcost⟩ := hpar n ((le_max_right _ _).trans hn)
  obtain ⟨hfiber,hlo,hup,hreg,hsample⟩ := hcost s t E E E m M mF MF L J B hs0 hsone ht hgap'
    hE le_rfl (Real.exp_pos _).le le_rfl hE le_rfl hm hM hME hmE hL.le hLE hJ hJE hB hBE hmFE hMF hMFE
  have hmF : 0 < mF := (by positivity : 0 < 1/(E*((1/(2:ℝ)^n)^s)^2)).trans_le hmFE
  exact hmain n ((le_max_left _ _).trans hn) s t E E E m M mF MF L J B (D/100)
    C T P V q G hs hs1 hgap ht hE hE hE hm hL hmF hMF hJ hB
    ((le_div_iff₀ (by norm_num : (0:ℝ) < 100)).2 (by simpa only [one_mul] using hD))
    hC hCchart hCsep hCball hT hunion hP hV hnear hweight hG (hfiber C hC)
    (by dsimp [D]; linarith) ((by norm_num : (2:ℝ) ≤ 100).trans hD) hlo hup hreg hsample
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped BigOperators
theorem frozen_packet_card_upper (N k : ℕ) {s t K m M B : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hK : 1 ≤ K) (hm : 0 < m) (hM : 0 ≤ M)
    (P : Finset (Space 2)) (T G : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPchart : InBoundedLineChart P)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t K P)
    (hT : ∀ x ∈ P, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ M ∧
      InBoundedLineChart (T x) ∧ NormalizedFiniteBallBound (1/(2:ℝ)^N) s K (T x) ∧
      ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^N) x l)
    (hband : ∀ a ∈ P.biUnion T, 2^k ≤ (G a).card ∧ (G a).card < 2^(k+1))
    (htotal : (∑ a ∈ P.biUnion T, ((G a).card:ℝ)) ≤ B) :
    ∀ a ∈ P.biUnion T, ((G a).card:ℝ) ≤
      2*B*((K*(80*(1/(2:ℝ)^N))^s*M)*(1+K*planarPotentialConstant s t))/m^2 := by
  have hb := packet_size_from_variable_incidence N hs hst hK hm.le hM
    (show 0 ≤ (2:ℝ)^k by positivity) P T hP hPchart hPball hT (fun a => (G a).card)
    (fun a ha => by exact_mod_cast (hband a ha).1) htotal
  intro a ha
  have hu : ((G a).card:ℝ) < (2:ℝ)^(k+1) := by exact_mod_cast (hband a ha).2
  have hk : (2:ℝ)^k ≤ B*((K*(80*(1/(2:ℝ)^N))^s*M)*(1+K*planarPotentialConstant s t))/m^2 :=
    (le_div_iff₀ (sq_pos_of_pos hm)).2 hb
  calc
    _ ≤ 2*(2:ℝ)^k := by simpa only [pow_succ,mul_comm] using hu.le
    _ ≤ 2*(B*((K*(80*(1/(2:ℝ)^N))^s*M)*(1+K*planarPotentialConstant s t))/m^2) :=
      mul_le_mul_of_nonneg_left hk (by norm_num)
    _ = _ := by ring
theorem frozen_packet_upper_power (N : ℕ) {κ s t K m M B E Δ : ℝ}
    (hκ : 0 < κ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hgap : κ ≤ t-s)
    (hK : 0 ≤ K) (hKup : K ≤ E) (_hm : 0 < m) (hM : 0 ≤ M)
    (hMup : M ≤ E/(1/(2:ℝ)^N)^s) (hmlo : 1/(E*(1/(2:ℝ)^N)^s) ≤ m)
    (_hB : 0 ≤ B) (hBup : B ≤ E/(Δ^s)^4)
    (hE : 1 ≤ E) (hΔ : 0 < Δ) (hρΔ : 1/(2:ℝ)^N ≤ Δ) :
    2*B*((K*(80*(1/(2:ℝ)^N))^s*M)*(1+K*planarPotentialConstant s t))/m^2 ≤
      (160*(1+projectionGapConstant κ))*E^6/(Δ^s)^2 := by
  have hE0 : 0 < E := zero_lt_one.trans_le hE
  have hρ : 0 < 1/(2:ℝ)^N := by positivity
  have hρs : 0 < (1/(2:ℝ)^N)^s := Real.rpow_pos_of_pos hρ _
  have hΔs : 0 < Δ^s := Real.rpow_pos_of_pos hΔ _
  have hscale : (1/(2:ℝ)^N)^s ≤ Δ^s := Real.rpow_le_rpow hρ.le hρΔ hs
  have hst : s < t := by linarith only [hκ,hgap]
  have hp := planarPotentialConstant_pos hst
  have hH := projectionGapConstant_pos hκ
  have h80 : (80:ℝ)^s ≤ 80 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 80) hs1
  have hA : K*(80*(1/(2:ℝ)^N))^s*M ≤ 80*E^2 := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 80) hρ.le]
    calc
      _ ≤ E*(80*(1/(2:ℝ)^N)^s)*(E/(1/(2:ℝ)^N)^s) := by gcongr
      _ = _ := by field_simp
  have hpot : 1+K*planarPotentialConstant s t ≤ (1+projectionGapConstant κ)*E := by
    calc
      _ ≤ 1+E*projectionGapConstant κ := by
        gcongr
        exact planarPotentialConstant_gap hκ hs1 hgap
      _ ≤ _ := by nlinarith only [hE]
  calc
    _ ≤ 2*(E/(Δ^s)^4)*((80*E^2)*((1+projectionGapConstant κ)*E))/
        (1/(E*(1/(2:ℝ)^N)^s))^2 := by gcongr
    _ = (160*(1+projectionGapConstant κ))*E^6*((1/(2:ℝ)^N)^s)^2/(Δ^s)^4 := by field_simp; ring
    _ ≤ (160*(1+projectionGapConstant κ))*E^6*(Δ^s)^2/(Δ^s)^4 := by gcongr
    _ = _ := by field_simp
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem packet_growth_gap {η C : ℝ} (hη : 0 < η) (hC : 0 ≤ C) :
    ∃ ε0 : ℝ, ∃ N0 : ℕ, 0 < ε0 ∧ 0 < N0 ∧
      ∀ (n : ℕ) (ε s B : ℝ), N0 ≤ n+2 → 0 ≤ ε → ε ≤ ε0 → 0 ≤ s →
      Real.exp ((2*s+η)*((n+2:ℕ):ℝ)*Real.log 2) ≤ B →
      B ≤ C*(Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2))^6/((1/(2:ℝ)^n)^s)^2 → False := by
  obtain ⟨ε0,N0,hε0,hN0,hcost⟩ := packet_polynomial_loss (by positivity : 0 < η/2) hC
  refine ⟨ε0,N0,hε0,hN0,?_⟩
  intro n ε s B hn hε hεup hs hlo hup
  let E := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let E0 := Real.exp (ε0*((n+2:ℕ):ℝ)*Real.log 2)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdepth : (0:ℝ) < (n+2:ℕ) := by positivity
  have hE : 1 ≤ E := Real.one_le_exp_iff.mpr (by positivity)
  have hEE : E ≤ E0 := Real.exp_le_exp.mpr (by gcongr)
  have hE6 : E^6 ≤ E0^48 := (pow_le_pow_left₀ (Real.exp_pos _).le hEE _).trans
    (pow_le_pow_right₀ (hE.trans hEE) (by norm_num))
  have hc := (hcost (n+2) hn).2.2.2
  have hpoly : (1:ℝ) ≤ (((n+2:ℕ):ℝ)+1)^2 := one_le_pow₀ (by
    have := Nat.cast_nonneg (α := ℝ) (n+2)
    linarith)
  have hCE : C*E^6 ≤ Real.exp ((η/2)*((n+2:ℕ):ℝ)*Real.log 2) := by
    apply le_trans _ hc
    calc
      C*E^6 ≤ C*E0^48 := mul_le_mul_of_nonneg_left hE6 hC
      _ ≤ C*((((n+2:ℕ):ℝ)+1)^2)*E0^48 := by
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC hpoly) (pow_nonneg (Real.exp_pos _).le _)
  have hstrict : C*E^6 < Real.exp (η*((n+2:ℕ):ℝ)*Real.log 2) := hCE.trans_lt
    (Real.exp_lt_exp.mpr (by nlinarith only [mul_pos (mul_pos hη hdepth) hlog]))
  have hpow : (1/(2:ℝ)^n)^s = Real.exp (-s*(n:ℝ)*Real.log 2) := by
    simpa only [div_pow,one_pow] using half_power_rpow_exp n s
  have heq : Real.exp ((2*s+η)*((n+2:ℕ):ℝ)*Real.log 2)*((1/(2:ℝ)^n)^s)^2 =
      Real.exp (η*((n+2:ℕ):ℝ)*Real.log 2+4*s*Real.log 2) := by
    rw [hpow,← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    push_cast
    ring
  have hscale : 0 < ((1/(2:ℝ)^n)^s)^2 := by positivity
  have hlower : Real.exp (η*((n+2:ℕ):ℝ)*Real.log 2) ≤
      Real.exp ((2*s+η)*((n+2:ℕ):ℝ)*Real.log 2)*((1/(2:ℝ)^n)^s)^2 := by
    rw [heq]
    exact Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
  have hupper : Real.exp ((2*s+η)*((n+2:ℕ):ℝ)*Real.log 2)*((1/(2:ℝ)^n)^s)^2 ≤ C*E^6 :=
    (mul_le_mul_of_nonneg_right hlo hscale.le).trans ((le_div_iff₀ hscale).1 hup)
  exact hstrict.not_ge (hlower.trans hupper)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped BigOperators
theorem frozen_coarse_packet_impossible {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < N0 ∧
    ∀ n : ℕ, N0 ≤ n+2 →
      let Δ := 1/(2:ℝ)^n
      let δ := 1/(2:ℝ)^(n+3)
      let E := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
      ∀ (s t m M mF MF L J B : ℝ) (C : Finset (Space 2))
        (T P : Space 2 → Finset (Space 2))
        (V : Space 2 → Space 2 → Finset (Space 2)) (q : Space 2 → Space 2 → Space 2)
        (G : Space 2 → Finset (Space 2)),
      κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 →
      0 < m → 0 ≤ M → M ≤ E/δ^s → 1/(E*δ^s) ≤ m →
      0 < L → L ≤ E/(δ^s)^2 → 0 < J → J ≤ E → 0 < B → B ≤ E/Δ^s →
      1/(E*(Δ^s)^2) ≤ mF → 0 < MF → MF ≤ E/(Δ^s)^2 →
      C.Nonempty → InBoundedLineChart C → FiniteSeparatedAt δ C →
      NormalizedFiniteBallBound δ t E C →
      (∀ x ∈ C, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ M ∧
        InBoundedLineChart (T x) ∧ FiniteSeparatedAt δ (T x) ∧
        NormalizedFiniteBallBound δ s E (T x) ∧ ∀ a ∈ T x, TubeIncident δ x a) →
      ((C.biUnion T).card:ℝ) ≤ L →
      (∀ x ∈ C, (P x).Nonempty ∧
        (∀ p ∈ P x, |p 0-x 0| ≤ Δ ∧ |p 1-x 1| ≤ Δ) ∧
        NormalizedFiniteBallBound Δ t E ((P x).image (localPacketPoint Δ (x 0) (x 1)))) →
      (∀ x ∈ C, ∀ p ∈ P x, mF ≤ ((V x p).card:ℝ) ∧ ((V x p).card:ℝ) ≤ MF ∧
        FiniteSeparatedAt (Δ^2) (V x p) ∧ NormalizedFiniteBallBound (Δ^2) s E (V x p) ∧
        ∀ l ∈ V x p, |l 0| ≤ 1 ∧ TubeIncident (Δ^2) p l) →
      (∀ x ∈ C, ∀ p ∈ P x, ∀ l ∈ V x p, dist l (q x l) ≤ Δ) →
      (∀ x ∈ C, ∀ a ∈ T x,
        ((∑ p ∈ P x, (V x p).card):ℝ) ≤ 2*J*B*(coarsePencilWeight (P x) (V x) (q x) a:ℝ)) →
      (∀ x ∈ C, ∀ p ∈ P x, ∀ l ∈ V x p, l ∈ G (q x l)) →
      (∃ k : ℕ, ∀ a ∈ C.biUnion T, 2^k ≤ (G a).card ∧ (G a).card < 2^(k+1)) →
      (∑ a ∈ C.biUnion T, ((G a).card:ℝ)) ≤ E/(Δ^s)^4 → False := by
  obtain ⟨εg,η,N1,hεg,hη,hN1,hgain⟩ := weak_coarse_packet_gain hκ hκ1
  let C0 := 160*(1+projectionGapConstant κ)
  have hC0 : 0 ≤ C0 := by
    have := projectionGapConstant_pos hκ
    dsimp [C0]
    positivity
  obtain ⟨εb,N2,hεb,hN2,hgapmain⟩ := packet_growth_gap hη hC0
  let ε := min εg εb
  refine ⟨ε,max N1 N2,lt_min hεg hεb,lt_of_lt_of_le hN1 (le_max_left _ _),?_⟩
  intro n hn
  dsimp only
  intro s t m M mF MF L J B C T P V q G hs hs1 hgap ht hm hM hME hmE hL hLE
    hJ hJE hB hBE hmFE hMF hMFE hC hCchart hCsep hCball hT hunion hP hV hnear hweight hG hband htotal
  let Δ := 1/(2:ℝ)^n
  let δ := 1/(2:ℝ)^(n+3)
  let E := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let Eg := Real.exp (εg*((n+2:ℕ):ℝ)*Real.log 2)
  have hε : 0 < ε := lt_min hεg hεb
  have hE : 1 ≤ E := Real.one_le_exp_iff.mpr (by positivity)
  have hEE : E ≤ Eg := Real.exp_le_exp.mpr (by
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hδs : 0 < δ^s := Real.rpow_pos_of_pos hδ _
  have hΔs : 0 < Δ^s := Real.rpow_pos_of_pos hΔ _
  have ball_mono {d u : ℝ} (hd : 0 ≤ d) {F : Finset (Space 2)}
      (h : NormalizedFiniteBallBound d u E F) : NormalizedFiniteBallBound d u Eg F := by
    intro z r hr hr1
    exact (h z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hEE (Real.rpow_nonneg (hd.trans hr) _)) (Nat.cast_nonneg _))
  have hMEg : M ≤ Eg/δ^s := hME.trans (div_le_div_of_nonneg_right hEE hδs.le)
  have hmEg : 1/(Eg*δ^s) ≤ m := le_trans (by gcongr) hmE
  have hLEg : L ≤ Eg/(δ^s)^2 := hLE.trans (div_le_div_of_nonneg_right hEE (sq_nonneg _))
  have hBEg : B ≤ Eg/Δ^s := hBE.trans (div_le_div_of_nonneg_right hEE hΔs.le)
  have hmFEg : 1/(Eg*(Δ^s)^2) ≤ mF := le_trans (by gcongr) hmFE
  have hMFEg : MF ≤ Eg/(Δ^s)^2 := hMFE.trans (div_le_div_of_nonneg_right hEE (sq_nonneg _))
  obtain ⟨a,ha,hlarge⟩ := hgain n ((le_max_left _ _).trans hn) s t m M mF MF L J B C T P V q G
    hs hs1 hgap ht hm hM hMEg hmEg hL hLEg hJ (hJE.trans hEE) hB hBEg hmFEg hMF hMFEg
    hC hCchart hCsep (ball_mono hδ.le hCball) (by
      intro x hx
      obtain ⟨hlo,hup,hchart,hsep,hball,hinc⟩ := hT x hx
      exact ⟨hlo,hup,hchart,hsep,ball_mono hδ.le hball,hinc⟩) hunion (by
      intro x hx
      obtain ⟨hp,hcell,hball⟩ := hP x hx
      exact ⟨hp,hcell,ball_mono hΔ.le hball⟩) (by
      intro x hx p hp
      obtain ⟨hlo,hup,hsep,hball,hinc⟩ := hV x hx p hp
      exact ⟨hlo,hup,hsep,ball_mono (sq_nonneg _) hball,hinc⟩) hnear hweight hG
  obtain ⟨k,hband⟩ := hband
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hsone : s ≤ 1 := by linarith only [hs1,hκ]
  have hst : s < t := by linarith only [hgap,hκ]
  have hge : κ ≤ t-s := by linarith only [hgap,hκ]
  have hfrozen := frozen_packet_card_upper (n+3) k hs0 hst hE hm hM C T G hC hCchart hCball
    (fun x hx => ⟨(hT x hx).1,(hT x hx).2.1,(hT x hx).2.2.1,
      (hT x hx).2.2.2.2.1,(hT x hx).2.2.2.2.2⟩) hband htotal a ha
  have hρΔ : δ ≤ Δ := by
    dsimp [δ,Δ]
    exact one_div_le_one_div_of_le (pow_pos (by norm_num : (0:ℝ) < 2) n)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_right n 3))
  have hsmall := frozen_packet_upper_power (n+3) hκ hs0 hsone hge (zero_le_one.trans hE)
    le_rfl hm hM hME hmE (by positivity : 0 ≤ E/(Δ^s)^4) le_rfl hE hΔ hρΔ
  exact hgapmain n ε s ((G a).card:ℝ) ((le_max_right _ _).trans hn) hε.le (min_le_right _ _)
    hs0 hlarge (hfrozen.trans hsmall)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem regular_packet_scale_budget {κ θ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < N0 ∧ ∀ n : ℕ, N0 ≤ n+2 →
      let N := n+2
      let K := Real.exp (ε*(N:ℝ)*Real.log 2)
      let D := K^2
      3 ≤ n ∧ 80 ≤ D ∧ projectionGapConstant κ ≤ D ∧
        13*K ≤ D ∧ 8*K ≤ D ∧ 10*(N:ℝ) ≤ D ∧
        D^40 ≤ Real.exp (θ*(N:ℝ)*Real.log 2) := by
  let ε := min (θ/80) 1
  let C := 80+projectionGapConstant κ
  have hε : 0 < ε := lt_min (by positivity) zero_lt_one
  have hH := projectionGapConstant_pos hκ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨N1,hN1,hpoly⟩ := dyadic_quadratic_loss hε hC
  refine ⟨ε,max N1 5,hε,min_le_right _ _,by omega,?_⟩
  intro n hn
  dsimp only
  let N := n+2
  let K := Real.exp (ε*(N:ℝ)*Real.log 2)
  have hN : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have hpoly' : C*((N:ℝ)+1)^2 ≤ K := hpoly N ((le_max_left _ _).trans hn)
  have hpoly1 : (1:ℝ) ≤ ((N:ℝ)+1)^2 := one_le_pow₀ (by linarith only [hN])
  have hCK : C ≤ K := (le_mul_of_one_le_right hC hpoly1).trans hpoly'
  have hK80 : 80 ≤ K := (show 80 ≤ C by dsimp [C]; linarith only [hH]).trans hCK
  have hK1 : 1 ≤ K := by linarith only [hK80]
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hKD : K ≤ K^2 := by nlinarith only [mul_le_mul_of_nonneg_left hK1 hK0]
  have h80poly : 80*((N:ℝ)+1)^2 ≤ K :=
    (mul_le_mul_of_nonneg_right (show 80 ≤ C by dsimp [C]; linarith only [hH]) (sq_nonneg _)).trans hpoly'
  have h13 : 13*K ≤ K^2 := by nlinarith only [mul_le_mul_of_nonneg_right hK80 hK0]
  have h8 : 8*K ≤ K^2 := by nlinarith only [mul_le_mul_of_nonneg_right hK80 hK0]
  refine ⟨by omega,hK80.trans hKD,?_,h13,h8,?_,?_⟩
  · exact (show projectionGapConstant κ ≤ C by dsimp [C]; linarith).trans (hCK.trans hKD)
  · have hh : 10*(N:ℝ) ≤ K := by nlinarith only [h80poly,hN,sq_nonneg (N:ℝ)]
    exact hh.trans hKD
  · change (K^2)^40 ≤ _
    rw [← pow_mul]
    change (Real.exp (ε*(N:ℝ)*Real.log 2))^(2*40) ≤ _
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have he : 80*ε ≤ θ := by
      have hh := min_le_left (θ/80) (1:ℝ)
      dsimp [ε]
      linarith only [hh]
    have hh := mul_le_mul_of_nonneg_right he (mul_nonneg hN (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
    convert hh using 1 <;> (first | rfl | (dsimp [N]; push_cast; ring))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem coarse_comparable_size_bound {ρ κ s t K L m D : ℝ}
    (hρ : 0 < ρ) (hκ : 0 < κ) (_hs : 0 ≤ s) (hs1 : s ≤ 1) (hgap : κ ≤ t-s)
    (hD : 80 ≤ D) (hK : 0 ≤ K) (hKD : K ≤ D^6)
    (_hL : 0 ≤ L) (hLD : L ≤ D/(ρ^s)^2) (hH : projectionGapConstant κ ≤ D)
    (hm : m ≤ 2*L*K*(80*ρ)^s*(1+K*planarPotentialConstant s t)) :
    2*m ≤ D^20/ρ^s := by
  have hD1 : 1 ≤ D := by linarith only [hD]
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hρs : 0 < ρ^s := Real.rpow_pos_of_pos hρ _
  have hst : s < t := by linarith only [hκ,hgap]
  have hp := planarPotentialConstant_pos hst
  have hpD : planarPotentialConstant s t ≤ D := (planarPotentialConstant_gap hκ hs1 hgap).trans hH
  have hD7 : 1 ≤ D^7 := one_le_pow₀ hD1
  have h80 : (80:ℝ)^s ≤ 80 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 80) hs1
  have hpot : 1+K*planarPotentialConstant s t ≤ 2*D^7 := by
    calc
      _ ≤ 1+D^6*D := by gcongr
      _ ≤ _ := by nlinarith only [hD7]
  have h640 : 640 ≤ D^6 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 80) hD 6
    norm_num at hh
    linarith only [hh]
  calc
    2*m ≤ 2*(2*L*K*(80*ρ)^s*(1+K*planarPotentialConstant s t)) := mul_le_mul_of_nonneg_left hm (by norm_num)
    _ = 4*L*K*((80:ℝ)^s*ρ^s)*(1+K*planarPotentialConstant s t) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 80) hρ.le]
      ring
    _ ≤ 4*(D/(ρ^s)^2)*D^6*(80*ρ^s)*(2*D^7) := by gcongr
    _ = 640*D^14/ρ^s := by field_simp; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hρs.le
      calc
        _ ≤ D^6*D^14 := mul_le_mul_of_nonneg_right h640 (pow_nonneg hD0 _)
        _ = _ := by ring
theorem coarse_weight_scale_bound {Δ s B D : ℝ}
    (hΔ : 0 < Δ) (hs1 : s ≤ 1) (hD : 80 ≤ D)
    (hB : B ≤ D^20/(Δ/8)^s) : B ≤ D^21/Δ^s := by
  have hD0 : 0 ≤ D := by linarith only [hD]
  have hΔs : 0 < Δ^s := Real.rpow_pos_of_pos hΔ _
  have h8 : (8:ℝ)^s ≤ D := by
    have hh : (8:ℝ)^s ≤ 8 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8) hs1
    exact hh.trans (by linarith only [hD])
  calc
    B ≤ D^20/(Δ/8)^s := hB
    _ = D^20*(8:ℝ)^s/Δ^s := by
      rw [Real.div_rpow hΔ.le (by norm_num : (0:ℝ) ≤ 8),div_div_eq_mul_div]
    _ ≤ D^20*D/Δ^s := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h8 (pow_nonneg hD0 _)) hΔs.le
    _ = _ := by ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped BigOperators
theorem bounded_planar_card_dyadic (N : ℕ) (P : Finset (Space 2))
    (hP : InBoundedLineChart P) (hsep : FiniteSeparatedAt (1/(2:ℝ)^N) P) :
    P.card ≤ 2^(2*N+5) := by
  have hball : ∀ p ∈ P, dist p 0 ≤ 2 := by
    intro p hp
    have hd := planar_dist_le_coordinate_sum p 0
    simp only [PiLp.zero_apply,sub_zero] at hd
    linarith only [hd,(hP p hp).1,(hP p hp).2]
  have hb := separated_ball_card P 0 (by positivity : 0 < 1/(2:ℝ)^N)
    (by norm_num : (0:ℝ) ≤ 2) hsep hball
  have hpow : (1:ℝ) ≤ 2^N := one_le_pow₀ (by norm_num)
  have hcalc : (2*(2:ℝ)/(1/2^N)+1)^2 ≤ (2:ℝ)^(2*N+5) := by
    calc
      _ = (4*(2:ℝ)^N+1)^2 := by field_simp; ring
      _ ≤ (5*(2:ℝ)^N)^2 := by gcongr; linarith only [hpow]
      _ ≤ 32*((2:ℝ)^N)^2 := by nlinarith only [sq_nonneg ((2:ℝ)^N)]
      _ = _ := by
        rw [show 2*N = N*2 by omega,pow_add,pow_mul]
        norm_num
        ring
  exact_mod_cast hb.trans hcalc
theorem packet_log_of_card_bound {m a : ℕ} (h : m ≤ 2^a) :
    Nat.log 2 m+1 ≤ a+1 :=
  Nat.add_le_add_right ((Nat.log_le_clog 2 m).trans (Nat.clog_le_of_le_pow h)) 1
theorem packet_incidence_log {a b : ℕ} (P : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) (hP : P.card ≤ 2^a)
    (hT : (P.biUnion T).card ≤ 2^b) :
    Nat.log 2 (∑ p ∈ P, (T p).card)+1 ≤ a+b+1 := by
  apply packet_log_of_card_bound
  calc
    _ ≤ ∑ _p ∈ P, 2^b := Finset.sum_le_sum fun p hp =>
      (Finset.card_le_card (Finset.subset_biUnion_of_mem T hp)).trans hT
    _ = P.card*2^b := by simp
    _ ≤ 2^a*2^b := Nat.mul_le_mul_right _ hP
    _ = _ := (pow_add _ _ _).symm
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped BigOperators
theorem small_union_card_dyadic (n : ℕ) {ε s : ℝ} (hε : ε ≤ 1) (hs : s ≤ 1)
    (m : ℕ) (hm : (m:ℝ) ≤ Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)/((1/(2:ℝ)^n)^s)^4) :
    m ≤ 2^(5*n+2) := by
  have hpow : (1/(2:ℝ)^n)^s = Real.exp (-s*(n:ℝ)*Real.log 2) := by
    simpa only [div_pow,one_pow] using half_power_rpow_exp n s
  have hbound : Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)/((1/(2:ℝ)^n)^s)^4 ≤
      (2:ℝ)^(5*n+2) := by
    rw [hpow,← Real.exp_nat_mul,← Real.exp_sub]
    have heq : (2:ℝ)^(5*n+2) = Real.exp (((5*n+2:ℕ):ℝ)*Real.log 2) := by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
    rw [heq]
    apply Real.exp_le_exp.mpr
    have he := mul_le_mul_of_nonneg_right hε (show 0 ≤ ((n+2:ℕ):ℝ) by positivity)
    have hs' := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) n)
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    push_cast at he ⊢
    nlinarith only [mul_le_mul_of_nonneg_right he hlog.le,mul_le_mul_of_nonneg_right hs' hlog.le]
  exact_mod_cast hm.trans hbound
theorem small_union_selection_logs (n : ℕ) {ε s : ℝ} (hε : ε ≤ 1) (hs : s ≤ 1)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2))
    (hP : InBoundedLineChart P) (hsep : FiniteSeparatedAt ((1/(2:ℝ)^n)^2) P)
    (hsmall : ((P.biUnion T).card:ℝ) ≤
      Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)/((1/(2:ℝ)^n)^s)^4) :
    Nat.log 2 P.card+1 ≤ 4*n+6 ∧
    Nat.log 2 (P.biUnion T).card+1 ≤ 5*n+3 ∧
    Nat.log 2 (∑ p ∈ P, (T p).card)+1 ≤ 9*n+8 := by
  have hscale : (1/(2:ℝ)^n)^2 = 1/(2:ℝ)^(2*n) := by
    rw [div_pow,one_pow,show 2*n = n*2 by omega,pow_mul]
  have hp := bounded_planar_card_dyadic (2*n) P hP (hscale ▸ hsep)
  have hu := small_union_card_dyadic n hε hs (P.biUnion T).card hsmall
  refine ⟨?_,?_,?_⟩
  · convert packet_log_of_card_bound hp using 1
    omega
  · simpa only [Nat.add_assoc] using packet_log_of_card_bound hu
  · convert packet_incidence_log P T hp hu using 1
    omega
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem uniform_small_cover_pencils (N : ℕ) {s t K L : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hK : 1 ≤ K) (hL : 0 ≤ L)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPchart : InBoundedLineChart P)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t K P)
    (hT : ∀ x ∈ P, (T x).Nonempty ∧ InBoundedLineChart (T x) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^N) s K (T x) ∧
      ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^N) x l)
    (hunion : ((P.biUnion T).card:ℝ) ≤ L) :
    let J := Nat.log 2 (P.biUnion T).card+1
    ∃ k : ℕ, ∃ R ⊆ P, R.Nonempty ∧ (P.card:ℝ) ≤ (J:ℝ)*(R.card:ℝ) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^N) t (K*(J:ℝ)) R ∧
      1/(2*K*(1/(2:ℝ)^N)^s) ≤ (2:ℝ)^k ∧
      (2:ℝ)^k ≤ 2*L*(K*(J:ℝ))*(80*(1/(2:ℝ)^N))^s*
        (1+(K*(J:ℝ))*planarPotentialConstant s t) ∧
      ∀ x ∈ R, (2:ℝ)^k ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ 2*(2:ℝ)^k := by
  let J := Nat.log 2 (P.biUnion T).card+1
  have hδ : 0 < 1/(2:ℝ)^N := by positivity
  have hδ1 : 1/(2:ℝ)^N ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hJ : (1:ℝ) ≤ J := by dsimp [J]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hKJ : 1 ≤ K*(J:ℝ) := hK.trans (le_mul_of_one_le_right hK0 hJ)
  obtain ⟨k,R,hRP,hR,hsize,hRball,hband⟩ := uniform_pencil_size_band hδ.le hK0 P T hP hPball
    (fun x hx => (hT x hx).1)
  have hTball (x : Space 2) (hx : x ∈ R) :
      NormalizedFiniteBallBound (1/(2:ℝ)^N) s (K*(J:ℝ)) (T x) := by
    intro z r hr hr1
    have hr0 : 0 ≤ r := hδ.le.trans hr
    have hk : K ≤ K*(J:ℝ) := le_mul_of_one_le_right hK0 hJ
    exact ((hT x (hRP hx)).2.2.1 z r hr hr1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hr0 _)) (Nat.cast_nonneg _))
  have hlarge := comparable_pencil_size_upper N hs hst hKJ (by positivity : 0 < (2:ℝ)^k) hL
    R T hR (fun x hx => hPchart x (hRP hx)) hRball (by
      intro x hx
      exact ⟨(hband x hx).1,(hband x hx).2,(hT x (hRP hx)).2.1,hTball x hx,(hT x (hRP hx)).2.2.2⟩)
    ((Nat.cast_le.mpr (Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left T hRP))).trans hunion)
  refine ⟨k,R,hRP,hR,hsize,hRball,?_,hlarge,hband⟩
  obtain ⟨x,hx⟩ := hR
  have hlow := finite_ball_bound_card_lower hδ hδ1 (hT x (hRP hx)).1 (hT x (hRP hx)).2.2.1
  have hh := mul_le_mul_of_nonneg_left (hband x hx).2 (show 0 ≤ K*(1/(2:ℝ)^N)^s by positivity)
  apply (div_le_iff₀ (by positivity : 0 < 2*K*(1/(2:ℝ)^N)^s)).2
  nlinarith only [hlow,hh]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped BigOperators
theorem regular_coarse_cover_alternative {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < N0 ∧ ∀ n : ℕ, N0 ≤ n+2 →
      let Δ := 1/(2:ℝ)^n
      let ρ := 1/(2:ℝ)^(n+3)
      let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
      ∀ s t : ℝ, κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 →
      ∀ P : Finset (Space 2), P.Nonempty →
        (∀ p ∈ P, |p 0| ≤ 1/8 ∧ |p 1| ≤ 1/8) →
        FiniteSeparatedAt (Δ^2) P → NormalizedFiniteBallBound (Δ^2) t K P →
        ((P.image (coarsePlanarRound ρ)).card:ℝ) ≤ K/Δ^t →
      ∀ V : Space 2 → Finset (Space 2),
        (∀ p ∈ P, (V p).Nonempty ∧ FiniteSeparatedAt (Δ^2) (V p) ∧
          NormalizedFiniteBallBound (Δ^2) s K (V p) ∧
          1/(K*(Δ^s)^2) ≤ ((V p).card:ℝ) ∧ ((V p).card:ℝ) ≤ K/(Δ^s)^2 ∧
          ∀ l ∈ V p, |l 0| ≤ 1/2 ∧ TubeIncident (Δ^2) p l) →
        ¬ (((P.biUnion V).card:ℝ) ≤ K/(Δ^s)^4 ∧
          (((P.biUnion V).image (coarsePlanarRound ρ)).card:ℝ) ≤ K/(ρ^s)^2) := by
  obtain ⟨θ,N1,hθ,hN1,hfalse⟩ := frozen_coarse_packet_impossible hκ hκ1
  obtain ⟨ε,N2,hε,hε1,hN2,hreserve⟩ := regular_packet_scale_budget hκ hθ
  refine ⟨ε,max N1 N2,hε,hε1,lt_of_lt_of_le hN1 (le_max_left _ _),?_⟩
  intro n hn
  dsimp only
  intro s t hs hs1 hgap ht P hP hPsmall hPsep hPball hpoint V hV hsmall
  let Δ := 1/(2:ℝ)^n
  let ρ := 1/(2:ℝ)^(n+3)
  let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let D := K^2
  let E := Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2)
  let S := fun c => P.filter fun p => coarsePlanarRound ρ p = c
  let Jv := Nat.log 2 (∑ p ∈ P, (V p).card)+1
  let Jf := Nat.log 2 (P.biUnion V).card+1
  obtain ⟨hn3,hD80,hHD,h13,h8,hdepth,hDE⟩ := hreserve n ((le_max_right _ _).trans hn)
  have hdepth' : 10*((n:ℝ)+2) ≤ D := by
    change 10*((n+2:ℕ):ℝ) ≤ D at hdepth
    simpa only [Nat.cast_add,Nat.cast_ofNat] using hdepth
  have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hΔs : 0 < Δ^s := Real.rpow_pos_of_pos hΔ _
  have hρs : 0 < ρ^s := Real.rpow_pos_of_pos hρ _
  have hK0 : 0 < K := Real.exp_pos _
  have hK1 : 1 ≤ K := Real.one_le_exp_iff.mpr (by positivity)
  have hD1 : 1 ≤ D := by change 1 ≤ K^2; exact one_le_pow₀ hK1
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hKD : K ≤ D := by change K ≤ K^2; nlinarith only [mul_le_mul_of_nonneg_right hK1 hK0.le]
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hsone : s ≤ 1 := by linarith only [hs1,hκ]
  have hst : s < t := by linarith only [hgap,hκ]
  have ht0 : 0 ≤ t := hs0.trans hst.le
  have hge : κ ≤ t-s := by linarith only [hgap,hκ]
  have powE (a : ℕ) (ha : a ≤ 40) : D^a ≤ E :=
    (pow_le_pow_right₀ hD1 ha).trans hDE
  have hDE' : D ≤ E := by simpa only [pow_one] using powE 1 (by norm_num)
  have hKE : K ≤ E := hKD.trans hDE'
  have hPchart : InBoundedLineChart P := fun p hp =>
    ⟨(hPsmall p hp).1.trans (by norm_num),(hPsmall p hp).2.trans (by norm_num)⟩
  obtain ⟨hJp,hJf,hJv⟩ := small_union_selection_logs n hε1 hsone P V hPchart hPsep hsmall.1
  have hJpD : (Nat.log 2 P.card+1:ℕ) ≤ D :=
    (Nat.cast_le.mpr hJp).trans (by push_cast; linarith only [hdepth',hn0])
  have hJvD : (Jv:ℝ) ≤ D :=
    (Nat.cast_le.mpr hJv).trans (by push_cast; linarith only [hdepth',hn0])
  have hJfD : (Jf:ℝ) ≤ D :=
    (Nat.cast_le.mpr hJf).trans (by push_cast; linarith only [hdepth',hn0])
  have hJv0 : 0 < (Jv:ℝ) := by dsimp [Jv]; positivity
  have hJf0 : 0 < (Jf:ℝ) := by dsimp [Jf]; positivity
  obtain ⟨C,hCP,hC,hCchart,hCsep,hCball,hcells,T,hT,hTU,hTUorig,hG,hGsum,hGmem,hnear⟩ :=
    regular_coarse_preparation n hn3 hs0 hsone ht0 ht hK1 hKD hD80 h13 P V hP hPsmall hPball
      (fun p hp => ⟨(hV p hp).1,(hV p hp).2.2.1,(hV p hp).2.2.2.2.2⟩)
      hJpD hJvD hpoint hsmall.2 hsmall.1
  let G := fineCoarsePacket ρ C (fun c => (S c).biUnion V)
  let Jc := Nat.log 2 (C.biUnion T).card+1
  have hCpow : (C.biUnion T).card ≤ 2^(5*n+6) := by
    have hu := small_union_card_dyadic n hε1 hsone (P.biUnion V).card hsmall.1
    have hc : (C.biUnion T).card ≤ 13*(P.biUnion V).card := by exact_mod_cast hTUorig
    calc
      _ ≤ 13*2^(5*n+2) := hc.trans (Nat.mul_le_mul_left _ hu)
      _ ≤ 16*2^(5*n+2) := Nat.mul_le_mul_right _ (by norm_num)
      _ = _ := by rw [show 5*n+6 = (5*n+2)+4 by omega,pow_add]; norm_num; ring
  have hJcD : (Jc:ℝ) ≤ D := by
    have hh := packet_log_of_card_bound hCpow
    have hh' : Jc ≤ 5*n+7 := by dsimp [Jc]; omega
    exact (Nat.cast_le.mpr hh').trans (by push_cast; linarith only [hdepth',hn0])
  have hJc1 : (1:ℝ) ≤ Jc := by dsimp [Jc]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hD5 : 1 ≤ D^5 := one_le_pow₀ hD1
  obtain ⟨k,R,hRC,hR,_,hRball,hmlow,hmup,hband⟩ := uniform_small_cover_pencils (n+3) hs0 hst hD5
    (show 0 ≤ D/(ρ^s)^2 by positivity) C T hC hCchart hCball
    (fun c hc => ⟨(hT c hc).1,(hT c hc).2.1,(hT c hc).2.2.2.1,
      fun a ha => ((hT c hc).2.2.2.2 a ha).1⟩) hTU
  let m := (2:ℝ)^k
  let Kc := D^5*(Jc:ℝ)
  have hm : 0 < m := by dsimp [m]; positivity
  have hKc : 1 ≤ Kc := hD5.trans (le_mul_of_one_le_right (pow_nonneg hD0 _) hJc1)
  have hKc6 : Kc ≤ D^6 := by
    calc
      _ ≤ D^5*D := mul_le_mul_of_nonneg_left hJcD (pow_nonneg hD0 _)
      _ = _ := by ring
  have hMM : 2*m ≤ D^20/ρ^s := coarse_comparable_size_bound hρ hκ hs0 hsone hge hD80
    (zero_le_one.trans hKc) hKc6 (by positivity) le_rfl hHD hmup
  have hmlow6 : 1/(D^6*ρ^s) ≤ m := by
    apply le_trans _ hmlow
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have hh : 2*D^5 ≤ D^6 := by
      calc
        _ ≤ D*D^5 := mul_le_mul_of_nonneg_right (by linarith only [hD80]) (pow_nonneg hD0 _)
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_right hh hρs.le
  have mono_ball {d u A B : ℝ} (hd : 0 ≤ d) (hAB : A ≤ B) {F : Finset (Space 2)}
      (hb : NormalizedFiniteBallBound d u A F) : NormalizedFiniteBallBound d u B F := by
    intro z r hr hr1
    exact (hb z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (hd.trans hr) _)) (Nat.cast_nonneg _))
  have hTreg (c : Space 2) (hc : c ∈ R) : NormalizedFiniteBallBound ρ s Kc (T c) :=
    mono_ball hρ.le (le_mul_of_one_le_right (pow_nonneg hD0 _) hJc1) (hT c (hRC hc)).2.2.2.1
  have hRu : R.biUnion T ⊆ C.biUnion T := Finset.biUnion_subset_biUnion_of_subset_left T hRC
  obtain ⟨Q,hQR,hQ,_,hQball,U,hU,hUsub,hUsum,hUband⟩ := frozen_coarse_configuration hρ
    (zero_le_one.trans hKc) hm (show 0 < 2*m by positivity) R T G hR hRball (by
      intro c hc
      exact ⟨(hband c hc).1,(hband c hc).2,(hT c (hRC hc)).2.1,(hT c (hRC hc)).2.2.1,
        hTreg c hc,fun a ha => ((hT c (hRC hc)).2.2.2.2 a ha).1⟩)
    (P.biUnion V).card (fun a ha => hG a (hRu ha))
  have hQC : Q ⊆ C := hQR.trans hRC
  have hUC : Q.biUnion U ⊆ C.biUnion T := hUsub.trans hRu
  have hF : 2*(Jf:ℝ)*(2*m)/m = 4*(Jf:ℝ) := by field_simp; norm_num
  have hF2 : 2*(Jf:ℝ)*(2*m)/m ≤ D^2 := by
    rw [hF]
    have hh : 4*D ≤ D^2 := by nlinarith only [hD80,hD0]
    exact (mul_le_mul_of_nonneg_left hJfD (by norm_num)).trans hh
  have hKF : Kc*(2*(Jf:ℝ)*(2*m)/m) ≤ E := by
    calc
      _ ≤ D^6*D^2 := mul_le_mul hKc6 hF2 (by positivity) (pow_nonneg hD0 _)
      _ = D^8 := by ring
      _ ≤ _ := powE 8 (by norm_num)
  have hm8 : 1/(D^8*ρ^s) ≤ m/(2*(Jf:ℝ)) := by
    calc
      _ ≤ (1/(D^6*ρ^s))/(2*D) := by
        rw [div_div]
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have hh : 2*D ≤ D^2 := by nlinarith only [hD80,hD0]
        calc
          _ = (2*D)*(D^6*ρ^s) := by ring
          _ ≤ D^2*(D^6*ρ^s) := mul_le_mul_of_nonneg_right hh (by positivity)
          _ = _ := by ring
      _ ≤ _ := by gcongr
  have hMfinal : 2*m ≤ E/ρ^s := hMM.trans (div_le_div_of_nonneg_right (powE 20 (by norm_num)) hρs.le)
  have hmfinal : 1/(E*ρ^s) ≤ m/(2*(Jf:ℝ)) := by
    apply le_trans _ hm8
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_right (powE 8 (by norm_num)) hρs.le
  have hρeq : ρ = Δ/8 := by dsimp [ρ,Δ]; rw [pow_add]; norm_num; ring
  have hBfinal : 2*m ≤ E/Δ^s := by
    have hh := coarse_weight_scale_bound hΔ hsone hD80 (B := 2*m) (by simpa only [hρeq] using hMM)
    exact hh.trans (div_le_div_of_nonneg_right (powE 21 (by norm_num)) hΔs.le)
  apply hfalse n ((le_max_left _ _).trans hn) s t (m/(2*(Jf:ℝ))) (2*m)
    (1/(K*(Δ^s)^2)) (K/(Δ^s)^2) (D/(ρ^s)^2) (Jv:ℝ) (2*m) Q U S
    (fun _ p => V p) (fun c l => roundedIncidentLine ρ c (l 0)) G hs hs1 hgap ht
    (by positivity) (by positivity) hMfinal hmfinal (by positivity)
    (div_le_div_of_nonneg_right hDE' (sq_nonneg _)) hJv0 (hJvD.trans hDE') (by positivity) hBfinal
    (by gcongr) (by positivity) (by gcongr) hQ
    (fun c hc => hCchart c (hQC hc)) (finiteSeparatedAt_subset hQC hCsep)
    (mono_ball hρ.le hKF hQball)
  · intro c hc
    obtain ⟨_,_,hlo,hup,hchart,hsep,hball,hinc⟩ := hU c hc
    exact ⟨hlo,hup,hchart,hsep,mono_ball hρ.le hKF hball,hinc⟩
  · exact (Nat.cast_le.mpr (Finset.card_le_card hUC)).trans hTU
  · intro c hc
    obtain ⟨hne,hrect,hball⟩ := hcells c (hQC hc)
    exact ⟨hne,hrect,mono_ball hΔ.le (powE 5 (by norm_num)) hball⟩
  · intro c hc p hp
    have hpP := (Finset.mem_filter.mp hp).1
    obtain ⟨_,hsep,hball,hlo,hup,hinc⟩ := hV p hpP
    exact ⟨hlo,hup,hsep,mono_ball (sq_nonneg Δ) hKE hball,
      fun l hl => ⟨(hinc l hl).1.trans (by norm_num),(hinc l hl).2⟩⟩
  · exact fun c hc p hp l hl => hnear c (hQC hc) p hp l hl
  · intro c hc a ha
    have haT := (hU c hc).1 ha
    have hw := ((hT c (hQC hc)).2.2.2.2 a haT).2
    have hcard := (hband c (hQR hc)).2
    exact hw.trans (by gcongr)
  · exact fun c hc p hp l hl => hGmem c (hQC hc) p hp l hl
  · exact hUband
  · exact (hUsum.trans (Finset.sum_le_sum_of_subset_of_nonneg hRu (fun a _ _ => Nat.cast_nonneg _))).trans
      (hGsum.trans (div_le_div_of_nonneg_right hDE' (pow_nonneg (Real.rpow_nonneg hΔ.le _) _)))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem uniform_packet_bounds (N : ℕ) {κ s t K D : ℝ}
    (hκ : 0 < κ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hgap : κ ≤ t-s)
    (hK : 1 ≤ K) (hKD : K ≤ D) (hD : 80 ≤ D) (hH : projectionGapConstant κ ≤ D)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPchart : InBoundedLineChart P)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t K P)
    (hT : ∀ x ∈ P, (T x).Nonempty ∧ InBoundedLineChart (T x) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^N) s K (T x) ∧
      ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^N) x l)
    (hunion : ((P.biUnion T).card:ℝ) ≤ D/((1/(2:ℝ)^N)^s)^2)
    (hlog : (Nat.log 2 (P.biUnion T).card+1:ℕ) ≤ D) :
    ∃ k : ℕ, ∃ R ⊆ P, R.Nonempty ∧ (P.card:ℝ) ≤ D*(R.card:ℝ) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^N) t (D^2) R ∧
      1/(D^2*(1/(2:ℝ)^N)^s) ≤ (2:ℝ)^k ∧
      (2:ℝ)^k ≤ D^9/(1/(2:ℝ)^N)^s ∧
      ∀ x ∈ R, (2:ℝ)^k ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ 2*(2:ℝ)^k := by
  let J := Nat.log 2 (P.biUnion T).card+1
  let δ := 1/(2:ℝ)^N
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδs : 0 < δ^s := Real.rpow_pos_of_pos hδ _
  have hD1 : 1 ≤ D := by linarith only [hD]
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hJ0 : 0 ≤ (J:ℝ) := Nat.cast_nonneg _
  have hKJ : K*(J:ℝ) ≤ D^2 := by
    calc
      _ ≤ D*D := mul_le_mul hKD hlog hJ0 hD0
      _ = _ := by ring
  have hst : s < t := by linarith only [hκ,hgap]
  have hp := planarPotentialConstant_pos hst
  have hpot : planarPotentialConstant s t ≤ D := (planarPotentialConstant_gap hκ hs1 hgap).trans hH
  have hD3 : 1 ≤ D^3 := one_le_pow₀ hD1
  have h320 : 320 ≤ D^3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 80) hD 3
    norm_num at hh
    linarith only [hh]
  have h80 : (80:ℝ)^s ≤ 80 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 80) hs1
  obtain ⟨k,R,hRP,hR,hsize,hRball,hlo,hup,hband⟩ := uniform_small_cover_pencils N hs hst hK
    (show 0 ≤ D/((1/(2:ℝ)^N)^s)^2 by positivity) P T hP hPchart hPball hT hunion
  refine ⟨k,R,hRP,hR,hsize.trans (mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg _)),?_,?_,?_,hband⟩
  · intro z r hr hr1
    exact (hRball z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKJ (Real.rpow_nonneg (hδ.le.trans hr) _)) (Nat.cast_nonneg _))
  · apply le_trans _ hlo
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have hh : 2*K ≤ D^2 := by
      have hd : 2 ≤ D := by linarith only [hD]
      have hh := mul_le_mul_of_nonneg_right hd hD0
      nlinarith only [hh,hKD]
    nlinarith only [mul_le_mul_of_nonneg_right hh hδs.le]
  · have hp' : 1+(K*(J:ℝ))*planarPotentialConstant s t ≤ 2*D^3 := by
      calc
        _ ≤ 1+D^2*D := by gcongr
        _ ≤ _ := by nlinarith only [hD3]
    calc
      (2:ℝ)^k ≤ 2*(D/(δ^s)^2)*(K*(J:ℝ))*(80*δ)^s*(1+(K*(J:ℝ))*planarPotentialConstant s t) := hup
      _ = 2*(D/(δ^s)^2)*(K*(J:ℝ))*((80:ℝ)^s*δ^s)*(1+(K*(J:ℝ))*planarPotentialConstant s t) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 80) hδ.le]
      _ ≤ 2*(D/(δ^s)^2)*D^2*(80*δ^s)*(2*D^3) := by gcongr
      _ = 320*D^6/δ^s := by field_simp; ring
      _ ≤ D^9/δ^s := by
        apply div_le_div_of_nonneg_right _ hδs.le
        calc
          _ ≤ D^3*D^6 := mul_le_mul_of_nonneg_right h320 (pow_nonneg hD0 _)
          _ = _ := by ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem general_regular_coarse_cover_alternative {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < N0 ∧ ∀ n : ℕ, N0 ≤ n+2 →
      let Δ := 1/(2:ℝ)^n
      let ρ := 1/(2:ℝ)^(n+3)
      let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
      ∀ s t : ℝ, κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 →
      ∀ P : Finset (Space 2), P.Nonempty →
        (∀ p ∈ P, |p 0| ≤ 1/8 ∧ |p 1| ≤ 1/8) →
        FiniteSeparatedAt (Δ^2) P → NormalizedFiniteBallBound (Δ^2) t K P →
        ((P.image (coarsePlanarRound ρ)).card:ℝ) ≤ K/Δ^t →
      ∀ V : Space 2 → Finset (Space 2),
        (∀ p ∈ P, (V p).Nonempty ∧ InBoundedLineChart (V p) ∧
          FiniteSeparatedAt (Δ^2) (V p) ∧ NormalizedFiniteBallBound (Δ^2) s K (V p) ∧
          ∀ l ∈ V p, |l 0| ≤ 1/2 ∧ TubeIncident (Δ^2) p l) →
        ¬ (((P.biUnion V).card:ℝ) ≤ K/(Δ^s)^4 ∧
          (((P.biUnion V).image (coarsePlanarRound ρ)).card:ℝ) ≤ K/(ρ^s)^2) := by
  obtain ⟨θ,N1,hθ,_,hN1,hmain⟩ := regular_coarse_cover_alternative hκ hκ1
  obtain ⟨ε,N2,hε,hε1,hN2,hreserve⟩ := regular_packet_scale_budget hκ hθ
  refine ⟨ε,max N1 N2,hε,hε1,lt_of_lt_of_le hN1 (le_max_left _ _),?_⟩
  intro n hn
  dsimp only
  intro s t hs hs1 hgap ht P hP hPsmall hPsep hPball hpoint V hV hsmall
  let Δ := 1/(2:ℝ)^n
  let ρ := 1/(2:ℝ)^(n+3)
  let δ := 1/(2:ℝ)^(2*n)
  let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let D := K^2
  let E := Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2)
  obtain ⟨_,hD80,hHD,_,_,hdepth,hDE⟩ := hreserve n ((le_max_right _ _).trans hn)
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hδ : δ = Δ^2 := by
    dsimp [δ,Δ]
    rw [show 2*n = n*2 by omega,pow_mul,div_pow,one_pow]
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδs : δ^s = (Δ^s)^2 := by
    rw [hδ,← Real.rpow_natCast_mul hΔ.le 2 s]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*s = s*2 by ring]
    simpa only [Nat.cast_ofNat] using Real.rpow_mul_natCast hΔ.le s 2
  have hδs2 : (δ^s)^2 = (Δ^s)^4 := by rw [hδs]; ring
  have hK0 : 0 < K := Real.exp_pos _
  have hK1 : 1 ≤ K := Real.one_le_exp_iff.mpr (by positivity)
  have hD1 : 1 ≤ D := by change 1 ≤ K^2; exact one_le_pow₀ hK1
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hKD : K ≤ D := by change K ≤ K^2; nlinarith only [mul_le_mul_of_nonneg_right hK1 hK0.le]
  have powE (a : ℕ) (ha : a ≤ 40) : D^a ≤ E := (pow_le_pow_right₀ hD1 ha).trans hDE
  have hKE : K ≤ E := hKD.trans (by simpa only [pow_one] using powE 1 (by norm_num))
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hsone : s ≤ 1 := by linarith only [hs1,hκ]
  have hge : κ ≤ t-s := by linarith only [hgap,hκ]
  have hPchart : InBoundedLineChart P := fun p hp =>
    ⟨(hPsmall p hp).1.trans (by norm_num),(hPsmall p hp).2.trans (by norm_num)⟩
  have hlog : (Nat.log 2 (P.biUnion V).card+1:ℕ) ≤ D := by
    have hh := (small_union_selection_logs n hε1 hsone P V hPchart hPsep hsmall.1).2.1
    have hd : 10*((n:ℝ)+2) ≤ D := by
      change 10*((n+2:ℕ):ℝ) ≤ D at hdepth
      simpa only [Nat.cast_add,Nat.cast_ofNat] using hdepth
    exact (Nat.cast_le.mpr hh).trans (by push_cast; have := Nat.cast_nonneg (α := ℝ) n; linarith only [hd,this])
  have hunion : ((P.biUnion V).card:ℝ) ≤ D/(δ^s)^2 := by
    rw [hδs2]
    exact hsmall.1.trans (div_le_div_of_nonneg_right hKD (pow_nonneg (Real.rpow_nonneg hΔ.le _) _))
  have hPballδ : NormalizedFiniteBallBound δ t K P := by rw [hδ]; exact hPball
  have hVδ (p : Space 2) (hp : p ∈ P) : (V p).Nonempty ∧ InBoundedLineChart (V p) ∧
      NormalizedFiniteBallBound δ s K (V p) ∧ ∀ l ∈ V p, TubeIncident δ p l := by
    rw [hδ]
    exact ⟨(hV p hp).1,(hV p hp).2.1,(hV p hp).2.2.2.1,
      fun l hl => ((hV p hp).2.2.2.2 l hl).2⟩
  obtain ⟨k,R,hRP,hR,_,hRball,hlo,hup,hband⟩ := uniform_packet_bounds (2*n) hκ hs0 hsone hge
    hK1 hKD hD80 hHD P V hP hPchart hPballδ hVδ hunion hlog
  have hRU : R.biUnion V ⊆ P.biUnion V := Finset.biUnion_subset_biUnion_of_subset_left V hRP
  have mono_ball {d u A B : ℝ} (hd : 0 ≤ d) (hAB : A ≤ B) {F : Finset (Space 2)}
      (hb : NormalizedFiniteBallBound d u A F) : NormalizedFiniteBallBound d u B F := by
    intro z r hr hr1
    exact (hb z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (hd.trans hr) _)) (Nat.cast_nonneg _))
  have hRball' : NormalizedFiniteBallBound (Δ^2) t E R := by
    rw [← hδ]
    exact mono_ball hδ0.le (powE 2 (by norm_num)) hRball
  refine hmain n ((le_max_left _ _).trans hn) s t hs hs1 hgap ht R hR
    (fun p hp => hPsmall p (hRP hp)) (finiteSeparatedAt_subset hRP hPsep) hRball' ?_ V ?_ ?_
  · calc
      _ ≤ ((P.image (coarsePlanarRound ρ)).card:ℝ) := Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image hRP))
      _ ≤ K/Δ^t := hpoint
      _ ≤ _ := div_le_div_of_nonneg_right hKE (Real.rpow_nonneg hΔ.le _)
  · intro p hp
    have htube := hV p (hRP hp)
    refine ⟨htube.1,htube.2.2.1,mono_ball (sq_nonneg Δ) hKE htube.2.2.2.1,?_,?_,htube.2.2.2.2⟩
    · have hc := (hband p hp).1
      have hl : 1/(E*δ^s) ≤ (2:ℝ)^k := by
        apply le_trans _ hlo
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_right (powE 2 (by norm_num)) (Real.rpow_nonneg hδ0.le _))
      rw [hδs] at hl
      exact hl.trans hc
    · have hu : 2*(2:ℝ)^k ≤ E/δ^s := by
        calc
          _ ≤ 2*(D^9/δ^s) := mul_le_mul_of_nonneg_left hup (by norm_num)
          _ ≤ D^10/δ^s := by
            rw [← mul_div_assoc]
            apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hδ0.le _)
            calc
              _ ≤ D*D^9 := mul_le_mul_of_nonneg_right (by linarith only [hD80]) (pow_nonneg hD0 _)
              _ = _ := by ring
          _ ≤ _ := div_le_div_of_nonneg_right (powE 10 (by norm_num)) (Real.rpow_nonneg hδ0.le _)
      rw [hδs] at hu
      exact (hband p hp).2.trans hu
  · constructor
    · exact (Nat.cast_le.mpr (Finset.card_le_card hRU)).trans
        (hsmall.1.trans (div_le_div_of_nonneg_right hKE (pow_nonneg (Real.rpow_nonneg hΔ.le _) _)))
    · exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image hRU))).trans
        (hsmall.2.trans (div_le_div_of_nonneg_right hKE (sq_nonneg _)))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem regular_refinement_contradiction {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) :
    ∃ ε : ℝ, ∃ N₀ : ℕ, 0 < ε ∧ 0 < N₀ ∧
      ∀ n : ℕ, N₀ ≤ n+2 → 3 ≤ n →
      let Δ := 1/(2:ℝ)^n
      let E := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
      ∀ s t u β D : ℝ, κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 →
        0 ≤ u → u < t → 0 < β → β < 1 → u = s*(1-β)+2*β →
        80 ≤ D → D^2 ≤ E → D^40 < E^β →
        planarPotentialConstant s t ≤ D → planarPotentialConstant u t ≤ D →
      ∀ P : Finset (Space 2), P.Nonempty →
        (∀ p ∈ P, |p 0| ≤ 1/8 ∧ |p 1| ≤ 1/8) →
        FiniteSeparatedAt (Δ^2) P → NormalizedFiniteBallBound (Δ^2) t D P →
        ((P.image (coarsePlanarRound (1/(2:ℝ)^(n+3)))).card:ℝ) ≤ D/Δ^t →
      ∀ V : Space 2 → Finset (Space 2),
        (∀ p ∈ P, InBoundedLineChart (V p) ∧ FiniteSeparatedAt (Δ^2) (V p) ∧
          ∀ l ∈ V p, |l 0| ≤ 1/2 ∧ TubeIncident (Δ^2) p l) →
        RegularRefinementData n s t D P V → ¬ ((P.biUnion V).card:ℝ) ≤ D/(Δ^s)^4 := by
  obtain ⟨ε,N₀,hε,_,hN₀,hmain⟩ := general_regular_coarse_cover_alternative hκ (hκ1.trans (by norm_num))
  refine ⟨ε,N₀,hε,hN₀,?_⟩
  intro n hn hn3
  dsimp only
  intro s t u β D hs hs1 hgap ht hu hut hβ hβ1 huEq hD hDE hpower hp hpu
    P hP hPsmall hPsep hPball hPcover V hV F hsmall
  let Δ := 1/(2:ℝ)^n
  let ρ := 1/(2:ℝ)^(n+3)
  let E := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let Q := F.cells.biUnion F.points
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hD1 : 1 ≤ D := by linarith only [hD]
  have hD0 : 0 < D := zero_lt_one.trans_le hD1
  have hDle : D ≤ E := (by nlinarith only [hD1] : D ≤ D^2).trans hDE
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hsone : s ≤ 1 := by linarith only [hs1,hκ]
  have hst : s < t := by linarith only [hgap,hκ]
  have hQP : Q ⊆ P := by
    intro p hp
    obtain ⟨c,hc,hp⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp ((F.point_data c hc).1 hp)).1
  have hQ : Q.Nonempty := by
    obtain ⟨c,hc⟩ := F.cells_nonempty
    obtain ⟨p,hp⟩ := (F.point_data c hc).2.1
    exact ⟨p,Finset.mem_biUnion.mpr ⟨c,hc,hp⟩⟩
  have mono {d v A B : ℝ} (hd : 0 ≤ d) (hAB : A ≤ B) {S : Finset (Space 2)}
      (hb : NormalizedFiniteBallBound d v A S) : NormalizedFiniteBallBound d v B S := by
    intro z r hr hr1
    exact (hb z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (hd.trans hr) _)) (Nat.cast_nonneg _))
  have hQball : NormalizedFiniteBallBound (Δ^2) t E Q := by
    have hb := normalized_finite_ball_bound_subset (sq_nonneg Δ) hD0.le hQP F.point_mass hPball
    exact mono (sq_nonneg Δ) (by simpa only [pow_two] using hDE) hb
  have hQunion : Q.biUnion F.fine ⊆ P.biUnion V := by
    intro l hl
    obtain ⟨p,hp,hl⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨c,hc,hpc⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_biUnion.mpr ⟨p,hQP hp,(F.fine_data c hc p hpc).1 hl⟩
  have hAupper : ¬ ((F.cells.biUnion F.pencils).card:ℝ) ≤ E/(13*(ρ^s)^2) := by
    intro hA
    apply hmain n hn s t hs hs1 hgap ht Q hQ (fun p hp => hPsmall p (hQP hp))
      (finiteSeparatedAt_subset hQP hPsep) hQball
    · exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image hQP))).trans
        (hPcover.trans (div_le_div_of_nonneg_right hDle (Real.rpow_nonneg hΔ.le _)))
    · intro p hp
      obtain ⟨c,hc,hpc⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hsub,hlo,_,hb⟩ := F.fine_data c hc p hpc
      have hpos : 0 < ((F.fine p).card:ℝ) := (by positivity : 0 < 1/(D*(Δ^s)^2)).trans_le hlo
      exact ⟨Finset.card_pos.mp (Nat.cast_pos.mp hpos),
        fun l hl => (hV p (hQP hp)).1 l (hsub hl),
        finiteSeparatedAt_subset hsub (hV p (hQP hp)).2.1,
        mono (sq_nonneg Δ) hDle hb,
        fun l hl => (hV p (hQP hp)).2.2 l (hsub hl)⟩
    · constructor
      · exact (Nat.cast_le.mpr (Finset.card_le_card hQunion)).trans
          (hsmall.trans (div_le_div_of_nonneg_right hDle (pow_nonneg (Real.rpow_nonneg hΔ.le _) _)))
      · apply F.coarse_cover.trans
        have hh := mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ) ≤ 13)
        change 13*((F.cells.biUnion F.pencils).card:ℝ) ≤ E/(ρ^s)^2
        exact hh.trans_eq (by field_simp)
  have ha : E/13 ≤ ((F.cells.biUnion F.pencils).card:ℝ)*(ρ^s)^2 := by
    have hh := (div_lt_iff₀ (by positivity : 0 < 13*(ρ^s)^2)).1 (lt_of_not_ge hAupper)
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 13)).2
    nlinarith only [hh]
  obtain ⟨c,hc⟩ := F.cells_nonempty
  have hbounded := regular_refinement_coarse_bound n F.level hn3 hD F.width_pos hs0 hsone hst
    hu hut hβ hβ1 huEq hp hpu F.cells (F.points c) (P.biUnion V) F.pencils F.fine F.packets c hc
    (F.point_data c hc).2.1 F.cells_chart F.cells_regular F.pencil_data
    (F.point_data c hc).2.2.1 (F.point_data c hc).2.2.2
    (fun p hp => ⟨(F.fine_data c hc p hp).2.1,(F.fine_data c hc p hp).2.2.1,
      (F.fine_data c hc p hp).2.2.2,
      fun l hl => (hV p (Finset.mem_filter.mp ((F.point_data c hc).1 hp)).1).2.2 l
        ((F.fine_data c hc p hp).1 hl)⟩)
    (F.packet_cover c hc) F.packet_band F.packet_sum hsmall
  have hEp : E^β ≤ 13^β*D^37 := by
    have hEE : E ≤ 13*(((F.cells.biUnion F.pencils).card:ℝ)*(ρ^s)^2) :=
      by
        convert (div_le_iff₀ (by norm_num : (0:ℝ) < 13)).1 ha using 1 <;> (first | rfl | ring)
    calc
      E^β ≤ (13*(((F.cells.biUnion F.pencils).card:ℝ)*(ρ^s)^2))^β :=
        Real.rpow_le_rpow (Real.exp_pos _).le hEE hβ.le
      _ = 13^β*(((F.cells.biUnion F.pencils).card:ℝ)*(ρ^s)^2)^β :=
        Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hbounded (by positivity)
  have h13 : (13:ℝ)^β ≤ D := by
    apply le_trans _ (show (13:ℝ) ≤ D by linarith only [hD])
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 13) hβ1.le
  have hh : E^β ≤ D^40 := calc
    E^β ≤ 13^β*D^37 := hEp
    _ ≤ D*D^37 := mul_le_mul_of_nonneg_right h13 (pow_nonneg hD0.le _)
    _ = D^38 := by ring
    _ ≤ D^40 := pow_le_pow_right₀ hD1 (by norm_num)
  exact (not_lt_of_ge hh) hpower
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped BigOperators
theorem regular_fine_gain {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < N0 ∧ ∀ n : ℕ, N0 ≤ n+2 →
      let Δ := 1/(2:ℝ)^n
      let ρ := 1/(2:ℝ)^(n+3)
      let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
      ∀ s t : ℝ, κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 →
      ∀ P : Finset (Space 2), P.Nonempty →
        (∀ p ∈ P, |p 0| ≤ 1/8 ∧ |p 1| ≤ 1/8) →
        FiniteSeparatedAt (Δ^2) P → NormalizedFiniteBallBound (Δ^2) t K P →
        ((P.image (coarsePlanarRound ρ)).card:ℝ) ≤ K/Δ^t →
      ∀ V : Space 2 → Finset (Space 2),
        (∀ p ∈ P, InBoundedLineChart (V p) ∧ FiniteSeparatedAt (Δ^2) (V p) ∧
          NormalizedFiniteBallBound (Δ^2) s K (V p) ∧
          1/(K*(Δ^s)^2) ≤ ((V p).card:ℝ) ∧ ((V p).card:ℝ) ≤ K/(Δ^s)^2 ∧
          ∀ l ∈ V p, |l 0| ≤ 1/2 ∧ TubeIncident (Δ^2) p l) →
        ¬ ((P.biUnion V).card:ℝ) ≤ K/(Δ^s)^4 := by
  obtain ⟨η,N1,hη,hN1,hfalse⟩ := regular_refinement_contradiction hκ hκ1
  let β := κ/4
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβ1 : β < 1 := by dsimp [β]; linarith only [hκ1]
  let θ := η*β/80
  have hθ : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨ε,N2,hε,hε1,_,hreserve⟩ := regular_packet_scale_budget hκ hθ
  refine ⟨ε,max N1 N2,hε,hε1,lt_of_lt_of_le hN1 (le_max_left _ _),?_⟩
  intro n hn
  dsimp only
  intro s t hs hs1 hgap ht P hP hPsmall hPsep hPball hpoint V hV hsmall
  let Δ := 1/(2:ℝ)^n
  let ρ := 1/(2:ℝ)^(n+3)
  let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let D := K^2
  let B := D^40
  let E := Real.exp (η*((n+2:ℕ):ℝ)*Real.log 2)
  let u := s*(1-β)+2*β
  obtain ⟨hn3,hD80,hHD,_,_,hdepth,hDB⟩ := hreserve n ((le_max_right _ _).trans hn)
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hK0 : 0 < K := Real.exp_pos _
  have hK1 : 1 ≤ K := Real.one_le_exp_iff.mpr (by positivity)
  have hKD : K ≤ D := by change K ≤ K^2; nlinarith only [mul_le_mul_of_nonneg_right hK1 hK0.le]
  have hD1 : 1 ≤ D := by linarith only [hD80]
  have hDB' : D ≤ B := by simpa only [pow_one] using pow_le_pow_right₀ hD1 (show 1 ≤ 40 by norm_num)
  have hKB : K ≤ B := hKD.trans hDB'
  have hB80 : 80 ≤ B := hD80.trans hDB'
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hsone : s ≤ 1 := by linarith only [hs1,hκ]
  have hst : s < t := by linarith only [hgap,hκ]
  have ht0 : 0 ≤ t := hs0.trans hst.le
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hs1 (show 0 ≤ 1-β by linarith only [hβ1])
    dsimp [u,β] at hh ⊢
    nlinarith only [hh,hκ,hκ1,sq_nonneg κ]
  have hgu : κ ≤ t-u := by
    have hh := mul_nonneg hs0 hβ.le
    dsimp [u,β] at hh ⊢
    nlinarith only [hgap,hκ,hh]
  have hut : u < t := by linarith only [hgu,hκ]
  have hp : planarPotentialConstant s t ≤ B :=
    (planarPotentialConstant_gap hκ hsone (by linarith only [hgap,hκ])).trans (hHD.trans hDB')
  have hpu : planarPotentialConstant u t ≤ B :=
    (planarPotentialConstant_gap hκ hu1 hgu).trans (hHD.trans hDB')
  have hN : 0 < ((n+2:ℕ):ℝ)*Real.log 2 := mul_pos (by positivity) (Real.log_pos (by norm_num))
  have hB2 : B^2 ≤ E := by
    calc
      B^2 ≤ (Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2))^2 := pow_le_pow_left₀ (by positivity) hDB _
      _ = Real.exp (2*(θ*((n+2:ℕ):ℝ)*Real.log 2)) := (Real.exp_nat_mul _ 2).symm
      _ ≤ E := by
        apply Real.exp_le_exp.mpr
        have hh : 2*θ ≤ η := by dsimp [θ]; nlinarith only [hη,hβ1]
        nlinarith only [mul_le_mul_of_nonneg_right hh hN.le]
  have hB40 : B^40 < E^β := by
    calc
      B^40 ≤ (Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2))^40 := pow_le_pow_left₀ (by positivity) hDB _
      _ = Real.exp (40*(θ*((n+2:ℕ):ℝ)*Real.log 2)) := (Real.exp_nat_mul _ 40).symm
      _ < Real.exp ((η*((n+2:ℕ):ℝ)*Real.log 2)*β) := by
        apply Real.exp_lt_exp.mpr
        have hh : 40*θ < η*β := by dsimp [θ]; nlinarith only [mul_pos hη hβ]
        nlinarith only [mul_lt_mul_of_pos_right hh hN]
      _ = E^β := Real.exp_mul _ _
  have hdepth' : 10*((n:ℝ)+2) ≤ D := by
    change 10*((n+2:ℕ):ℝ) ≤ D at hdepth
    simpa only [Nat.cast_add,Nat.cast_ofNat] using hdepth
  have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hPchart : InBoundedLineChart P := fun p hp =>
    ⟨(hPsmall p hp).1.trans (by norm_num),(hPsmall p hp).2.trans (by norm_num)⟩
  obtain ⟨hJp,_,hJv⟩ := small_union_selection_logs n hε1 hsone P V hPchart hPsep hsmall
  have hJpD : (Nat.log 2 P.card+1:ℕ) ≤ D :=
    (Nat.cast_le.mpr hJp).trans (by push_cast; linarith only [hdepth',hn0])
  have hJvD : (Nat.log 2 (∑ p ∈ P, (V p).card)+1:ℕ) ≤ D :=
    (Nat.cast_le.mpr hJv).trans (by push_cast; linarith only [hdepth',hn0])
  have hUpow : 13*(P.biUnion V).card ≤ 2^(5*n+6) := by
    have hh := small_union_card_dyadic n hε1 hsone (P.biUnion V).card hsmall
    calc
      _ ≤ 13*2^(5*n+2) := Nat.mul_le_mul_left _ hh
      _ ≤ 16*2^(5*n+2) := Nat.mul_le_mul_right _ (by norm_num)
      _ = _ := by rw [show 5*n+6 = (5*n+2)+4 by omega,pow_add]; norm_num; ring
  have hJall : (Nat.log 2 (13*(P.biUnion V).card)+1:ℕ) ≤ D := by
    have hh := packet_log_of_card_bound hUpow
    exact (Nat.cast_le.mpr hh).trans (by push_cast; linarith only [hdepth',hn0])
  obtain ⟨F⟩ := regular_refinement_preparation n hn3 hs0 hsone ht0 ht hK1 hKD hD80 P V hP hPsmall hPball
    (fun p hp => ⟨(div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_right hKD (sq_nonneg _))).trans (hV p hp).2.2.2.1,
      (hV p hp).2.2.2.2.1.trans (div_le_div_of_nonneg_right hKD (sq_nonneg _)),
      (hV p hp).2.2.1,(hV p hp).2.2.2.2.2⟩) hJpD hJvD hJall hpoint
  have hPballB : NormalizedFiniteBallBound (Δ^2) t B P := by
    intro z r hr hr1
    exact (hPball z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKB (Real.rpow_nonneg ((sq_nonneg Δ).trans hr) _))
      (Nat.cast_nonneg _))
  exact hfalse n ((le_max_left _ _).trans hn) hn3 s t u β B hs hs1 hgap ht
    hu0 hut hβ hβ1 rfl hB80 hB2 hB40 hp hpu P hP hPsmall hPsep hPballB
    (hpoint.trans (div_le_div_of_nonneg_right hKB (Real.rpow_nonneg hΔ.le _))) V
    (fun p hp => ⟨(hV p hp).1,(hV p hp).2.1,(hV p hp).2.2.2.2.2⟩) F
    (hsmall.trans (div_le_div_of_nonneg_right hKB (pow_nonneg (Real.rpow_nonneg hΔ.le _) _)))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem general_regular_fine_gain {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < N0 ∧ ∀ n : ℕ, N0 ≤ n+2 →
      let Δ := 1/(2:ℝ)^n
      let ρ := 1/(2:ℝ)^(n+3)
      let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
      ∀ s t : ℝ, κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 →
      ∀ P : Finset (Space 2), P.Nonempty →
        (∀ p ∈ P, |p 0| ≤ 1/8 ∧ |p 1| ≤ 1/8) →
        FiniteSeparatedAt (Δ^2) P → NormalizedFiniteBallBound (Δ^2) t K P →
        ((P.image (coarsePlanarRound ρ)).card:ℝ) ≤ K/Δ^t →
      ∀ V : Space 2 → Finset (Space 2),
        (∀ p ∈ P, (V p).Nonempty ∧ InBoundedLineChart (V p) ∧
          FiniteSeparatedAt (Δ^2) (V p) ∧ NormalizedFiniteBallBound (Δ^2) s K (V p) ∧
          ∀ l ∈ V p, |l 0| ≤ 1/2 ∧ TubeIncident (Δ^2) p l) →
        ¬ ((P.biUnion V).card:ℝ) ≤ K/(Δ^s)^4 := by
  obtain ⟨θ,N1,hθ,_,hN1,hmain⟩ := regular_fine_gain hκ hκ1
  obtain ⟨ε,N2,hε,hε1,hN2,hreserve⟩ := regular_packet_scale_budget hκ hθ
  refine ⟨ε,max N1 N2,hε,hε1,lt_of_lt_of_le hN1 (le_max_left _ _),?_⟩
  intro n hn
  dsimp only
  intro s t hs hs1 hgap ht P hP hPsmall hPsep hPball hpoint V hV hsmall
  let Δ := 1/(2:ℝ)^n
  let ρ := 1/(2:ℝ)^(n+3)
  let δ := 1/(2:ℝ)^(2*n)
  let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let D := K^2
  let E := Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2)
  obtain ⟨_,hD80,hHD,_,_,hdepth,hDE⟩ := hreserve n ((le_max_right _ _).trans hn)
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hδ : δ = Δ^2 := by
    dsimp [δ,Δ]
    rw [show 2*n = n*2 by omega,pow_mul,div_pow,one_pow]
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδs : δ^s = (Δ^s)^2 := by
    rw [hδ,← Real.rpow_natCast_mul hΔ.le 2 s]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*s = s*2 by ring]
    simpa only [Nat.cast_ofNat] using Real.rpow_mul_natCast hΔ.le s 2
  have hδs2 : (δ^s)^2 = (Δ^s)^4 := by rw [hδs]; ring
  have hK0 : 0 < K := Real.exp_pos _
  have hK1 : 1 ≤ K := Real.one_le_exp_iff.mpr (by positivity)
  have hD1 : 1 ≤ D := by change 1 ≤ K^2; exact one_le_pow₀ hK1
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hKD : K ≤ D := by change K ≤ K^2; nlinarith only [mul_le_mul_of_nonneg_right hK1 hK0.le]
  have powE (a : ℕ) (ha : a ≤ 40) : D^a ≤ E := (pow_le_pow_right₀ hD1 ha).trans hDE
  have hKE : K ≤ E := hKD.trans (by simpa only [pow_one] using powE 1 (by norm_num))
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hsone : s ≤ 1 := by linarith only [hs1,hκ]
  have hge : κ ≤ t-s := by linarith only [hgap,hκ]
  have hPchart : InBoundedLineChart P := fun p hp =>
    ⟨(hPsmall p hp).1.trans (by norm_num),(hPsmall p hp).2.trans (by norm_num)⟩
  have hlog : (Nat.log 2 (P.biUnion V).card+1:ℕ) ≤ D := by
    have hh := (small_union_selection_logs n hε1 hsone P V hPchart hPsep hsmall).2.1
    have hd : 10*((n:ℝ)+2) ≤ D := by
      change 10*((n+2:ℕ):ℝ) ≤ D at hdepth
      simpa only [Nat.cast_add,Nat.cast_ofNat] using hdepth
    exact (Nat.cast_le.mpr hh).trans (by push_cast; have := Nat.cast_nonneg (α := ℝ) n; linarith only [hd,this])
  have hunion : ((P.biUnion V).card:ℝ) ≤ D/(δ^s)^2 := by
    rw [hδs2]
    exact hsmall.trans (div_le_div_of_nonneg_right hKD (pow_nonneg (Real.rpow_nonneg hΔ.le _) _))
  have hPballδ : NormalizedFiniteBallBound δ t K P := by rw [hδ]; exact hPball
  have hVδ (p : Space 2) (hp : p ∈ P) : (V p).Nonempty ∧ InBoundedLineChart (V p) ∧
      NormalizedFiniteBallBound δ s K (V p) ∧ ∀ l ∈ V p, TubeIncident δ p l := by
    rw [hδ]
    exact ⟨(hV p hp).1,(hV p hp).2.1,(hV p hp).2.2.2.1,
      fun l hl => ((hV p hp).2.2.2.2 l hl).2⟩
  obtain ⟨k,R,hRP,hR,_,hRball,hlo,hup,hband⟩ := uniform_packet_bounds (2*n) hκ hs0 hsone hge
    hK1 hKD hD80 hHD P V hP hPchart hPballδ hVδ hunion hlog
  have hRU : R.biUnion V ⊆ P.biUnion V := Finset.biUnion_subset_biUnion_of_subset_left V hRP
  have mono_ball {d u A B : ℝ} (hd : 0 ≤ d) (hAB : A ≤ B) {F : Finset (Space 2)}
      (hb : NormalizedFiniteBallBound d u A F) : NormalizedFiniteBallBound d u B F := by
    intro z r hr hr1
    exact (hb z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (hd.trans hr) _)) (Nat.cast_nonneg _))
  have hRball' : NormalizedFiniteBallBound (Δ^2) t E R := by
    rw [← hδ]
    exact mono_ball hδ0.le (powE 2 (by norm_num)) hRball
  refine hmain n ((le_max_left _ _).trans hn) s t hs hs1 hgap ht R hR
    (fun p hp => hPsmall p (hRP hp)) (finiteSeparatedAt_subset hRP hPsep) hRball' ?_ V ?_ ?_
  · calc
      _ ≤ ((P.image (coarsePlanarRound ρ)).card:ℝ) := Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image hRP))
      _ ≤ K/Δ^t := hpoint
      _ ≤ _ := div_le_div_of_nonneg_right hKE (Real.rpow_nonneg hΔ.le _)
  · intro p hp
    have htube := hV p (hRP hp)
    refine ⟨htube.2.1,htube.2.2.1,mono_ball (sq_nonneg Δ) hKE htube.2.2.2.1,?_,?_,htube.2.2.2.2⟩
    · have hc := (hband p hp).1
      have hl : 1/(E*δ^s) ≤ (2:ℝ)^k := by
        apply le_trans _ hlo
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_right (powE 2 (by norm_num)) (Real.rpow_nonneg hδ0.le _))
      rw [hδs] at hl
      exact hl.trans hc
    · have hu : 2*(2:ℝ)^k ≤ E/δ^s := by
        calc
          _ ≤ 2*(D^9/δ^s) := mul_le_mul_of_nonneg_left hup (by norm_num)
          _ ≤ D^10/δ^s := by
            rw [← mul_div_assoc]
            apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hδ0.le _)
            calc
              _ ≤ D*D^9 := mul_le_mul_of_nonneg_right (by linarith only [hD80]) (pow_nonneg hD0 _)
              _ = _ := by ring
          _ ≤ _ := div_le_div_of_nonneg_right (powE 10 (by norm_num)) (Real.rpow_nonneg hδ0.le _)
      rw [hδs] at hu
      exact (hband p hp).2.trans hu
  · exact (Nat.cast_le.mpr (Finset.card_le_card hRU)).trans
      (hsmall.trans (div_le_div_of_nonneg_right hKE (pow_nonneg (Real.rpow_nonneg hΔ.le _) _)))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem unlocalCellLine_four_dist (l m : Space 2) :
    dist (unlocalCellLine 4 0 0 l) (unlocalCellLine 4 0 0 m) ≤ 4*dist l m := by
  have h := EuclideanSpace.dist_sq_eq l m
  have h' := EuclideanSpace.dist_sq_eq (unlocalCellLine 4 0 0 l) (unlocalCellLine 4 0 0 m)
  simp only [Fin.sum_univ_two,Real.dist_eq,sq_abs] at h h'
  change dist (unlocalCellLine 4 0 0 l) (unlocalCellLine 4 0 0 m)^2 =
    (l 0-m 0)^2+((4*l 1-l 0*0+0)-(4*m 1-m 0*0+0))^2 at h'
  nlinarith [sq_nonneg (l 0-m 0),dist_nonneg (x := l) (y := m),
    dist_nonneg (x := unlocalCellLine 4 0 0 l) (y := unlocalCellLine 4 0 0 m)]
theorem localCellLine_four_separated {δ : ℝ} (T : Finset (Space 2))
    (hT : FiniteSeparatedAt δ T) :
    FiniteSeparatedAt (δ/4) (T.image (localCellLine 4 0 0)) := by
  intro l hl m hm hlm
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hm
  have hsep := hT a ha b hb (fun he => hlm (congrArg (localCellLine 4 0 0) he))
  have hd := unlocalCellLine_four_dist (localCellLine 4 0 0 a) (localCellLine 4 0 0 b)
  rw [localCellLine_leftInverse (by norm_num) 0 0 a,
    localCellLine_leftInverse (by norm_num) 0 0 b] at hd
  linarith
theorem localCellLine_four_regular {δ s K : ℝ} (hδ : 0 < δ)
    (hs : 0 ≤ s) (hK : 1 ≤ K) (T : Finset (Space 2))
    (hT : NormalizedFiniteBallBound δ s K T) :
    NormalizedFiniteBallBound (δ/4) s (K*4^s) (T.image (localCellLine 4 0 0)) := by
  intro z r hr _
  have hr0 : 0 < r := (by linarith : 0 < δ/4).trans_le hr
  let w := unlocalCellLine 4 0 0 z
  have hsub : (T.image (localCellLine 4 0 0)).filter (fun l => dist l z ≤ r) ⊆
      (T.filter (fun l => dist l w ≤ 4*r)).image (localCellLine 4 0 0) := by
    intro l hl
    obtain ⟨hl,hlr⟩ := Finset.mem_filter.mp hl
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
    refine Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,?_⟩,rfl⟩
    have hh := unlocalCellLine_four_dist (localCellLine 4 0 0 a) z
    rw [localCellLine_leftInverse (by norm_num) 0 0 a] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hlr (by norm_num))
  rw [Finset.card_image_of_injective _ (localCellLine_injective (by norm_num) 0 0)]
  calc
    _ ≤ ((T.filter (fun l => dist l w ≤ 4*r)).card:ℝ) :=
      Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_image_le)
    _ ≤ K*(4*r)^s*(T.card:ℝ) := normalized_ball_bound_all_radii hs hK hT w (4*r)
      (by linarith only [hr])
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr0.le]; ring
theorem planarQuarter_eq_local (p : Space 2) : planarQuarter p = localPacketPoint 4 0 0 p := by
  ext i
  fin_cases i <;> simp [planarQuarter_apply,localPacketPoint]
theorem planarQuarter_incident {δ : ℝ} {p l : Space 2} (h : TubeIncident δ p l) :
    TubeIncident (δ/4) (planarQuarter p) (localCellLine 4 0 0 l) := by
  rw [planarQuarter_eq_local]
  exact localCellLine_incident (by norm_num) 0 0 p l h
theorem localCellLine_four_chart (T : Finset (Space 2)) (hT : InBoundedLineChart T) :
    InBoundedLineChart (T.image (localCellLine 4 0 0)) := by
  intro l hl
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
  constructor
  · exact (hT a ha).1
  · change |(a 0*0+a 1-0)/(4:ℝ)| ≤ 1
    rw [abs_div]
    norm_num only [mul_zero,zero_add,sub_zero,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    linarith only [(hT a ha).2]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped BigOperators
theorem planarQuarter_coarse_cover {ρ : ℝ} (hρ : 0 < ρ) (P : Finset (Space 2)) :
    (((P.image planarQuarter).image (coarsePlanarRound (ρ/2))).card:ℝ) ≤
      25*((P.image (coarsePlanarRound ρ)).card:ℝ) := by
  let C := P.image (coarsePlanarRound ρ)
  let S := fun c => P.filter fun p => coarsePlanarRound ρ p = c
  let A := fun c => ((S c).image planarQuarter).image (coarsePlanarRound (ρ/2))
  have hρ' : 0 < ρ/2 := by positivity
  have hA (c : Space 2) (_hc : c ∈ C) : ((A c).card:ℝ) ≤ 25 := by
    have hwithin : ∀ z ∈ A c, dist z (planarQuarter c) ≤ 2*(ρ/2) := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
      have hpc := (Finset.mem_filter.mp hp).2
      have hd := coarsePlanarRound_near hρ p
      rw [hpc] at hd
      have hquarter : dist (planarQuarter p) (planarQuarter c) ≤ ρ/4 := by
        rw [planarQuarter_dist]
        exact div_le_div_of_nonneg_right hd (by norm_num)
      have hnear := coarsePlanarRound_near hρ' (planarQuarter p)
      rw [dist_comm] at hnear
      have htri := dist_triangle (coarsePlanarRound (ρ/2) (planarQuarter p))
        (planarQuarter p) (planarQuarter c)
      linarith
    have hh := separated_ball_card (A c) (planarQuarter c) hρ'
      (r := 2*(ρ/2)) (by positivity)
      (coarsePlanarRound_separated hρ' ((S c).image planarQuarter)) hwithin
    have he : (2*(2*(ρ/2))/(ρ/2)+1)^2 = (25:ℝ) := by field_simp; ring
    rwa [he] at hh
  have hcover : (P.image planarQuarter).image (coarsePlanarRound (ρ/2)) ⊆ C.biUnion A := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_biUnion.mpr ⟨coarsePlanarRound ρ p,Finset.mem_image_of_mem _ hp,?_⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp,rfl⟩))
  calc
    _ ≤ ((C.biUnion A).card:ℝ) := Nat.cast_le.mpr (Finset.card_le_card hcover)
    _ ≤ ∑ c ∈ C, ((A c).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ C, (25:ℝ) := Finset.sum_le_sum hA
    _ = _ := by simp; ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem planarQuarter_left_inverse (p : Space 2) : (4:ℝ) • planarQuarter p = p := by
  rw [planarQuarter,smul_smul]
  norm_num
theorem quarterPencils_at (V : Space 2 → Finset (Space 2)) (p : Space 2) :
    quarterPencils V (planarQuarter p) = (V p).image (localCellLine 4 0 0) := by
  rw [quarterPencils,planarQuarter_left_inverse]
theorem quarterPencils_union (P : Finset (Space 2)) (V : Space 2 → Finset (Space 2)) :
    (P.image planarQuarter).biUnion (quarterPencils V) =
      (P.biUnion V).image (localCellLine 4 0 0) := by
  ext l
  constructor
  · intro hl
    obtain ⟨z,hz,hl⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    rw [quarterPencils_at] at hl
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨p,hp,ha⟩)
  · intro hl
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨p,hp,ha⟩ := Finset.mem_biUnion.mp ha
    refine Finset.mem_biUnion.mpr ⟨planarQuarter p,Finset.mem_image_of_mem _ hp,?_⟩
    rw [quarterPencils_at]
    exact Finset.mem_image_of_mem _ ha
theorem quarterPencils_union_card (P : Finset (Space 2)) (V : Space 2 → Finset (Space 2)) :
    ((P.image planarQuarter).biUnion (quarterPencils V)).card = (P.biUnion V).card := by
  rw [quarterPencils_union,Finset.card_image_of_injective _ (localCellLine_injective (by norm_num) 0 0)]
theorem quarterPencils_data {δ s K : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) (hK : 1 ≤ K)
    (P : Finset (Space 2)) (V : Space 2 → Finset (Space 2))
    (hV : ∀ p ∈ P, (V p).Nonempty ∧ InBoundedLineChart (V p) ∧
      FiniteSeparatedAt δ (V p) ∧ NormalizedFiniteBallBound δ s K (V p) ∧
      ∀ l ∈ V p, |l 0| ≤ 1/2 ∧ TubeIncident δ p l) :
    ∀ z ∈ P.image planarQuarter,
      (quarterPencils V z).Nonempty ∧ InBoundedLineChart (quarterPencils V z) ∧
      FiniteSeparatedAt (δ/4) (quarterPencils V z) ∧
      NormalizedFiniteBallBound (δ/4) s (K*4^s) (quarterPencils V z) ∧
      ∀ l ∈ quarterPencils V z, |l 0| ≤ 1/2 ∧ TubeIncident (δ/4) z l := by
  intro z hz
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
  rw [quarterPencils_at]
  have hv := hV p hp
  refine ⟨hv.1.image _,localCellLine_four_chart _ hv.2.1,
    localCellLine_four_separated _ hv.2.2.1,
    localCellLine_four_regular hδ hs hK _ hv.2.2.2.1,?_⟩
  intro l hl
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
  exact ⟨(hv.2.2.2.2 a ha).1,planarQuarter_incident (hv.2.2.2.2 a ha).2⟩
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem chart_gain_budget {θ : ℝ} (hθ : 0 < θ) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < N0 ∧ ∀ n : ℕ, N0 ≤ n+2 →
      400*Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2) ≤
        Real.exp (θ*((n+3:ℕ):ℝ)*Real.log 2) := by
  let ε := min (θ/2) 1
  have hε : 0 < ε := lt_min (by positivity) zero_lt_one
  obtain ⟨N0,hN0,hpoly⟩ := dyadic_quadratic_loss (by positivity : 0 < θ/2)
    (by norm_num : (0:ℝ) ≤ 400)
  refine ⟨ε,N0,hε,min_le_right _ _,hN0,?_⟩
  intro n hn
  have hN : 0 ≤ ((n+2:ℕ):ℝ) := Nat.cast_nonneg _
  have hsq : (1:ℝ) ≤ (((n+2:ℕ):ℝ)+1)^2 := one_le_pow₀ (by linarith only [hN])
  have h400 : (400:ℝ) ≤ Real.exp ((θ/2)*((n+2:ℕ):ℝ)*Real.log 2) :=
    (by nlinarith only [hsq] : (400:ℝ) ≤ 400*(((n+2:ℕ):ℝ)+1)^2).trans (hpoly (n+2) hn)
  have hexp : Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2) ≤
      Real.exp ((θ/2)*((n+2:ℕ):ℝ)*Real.log 2) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hN)
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  calc
    _ ≤ Real.exp ((θ/2)*((n+2:ℕ):ℝ)*Real.log 2)*
        Real.exp ((θ/2)*((n+2:ℕ):ℝ)*Real.log 2) :=
      mul_le_mul h400 hexp (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hstep : ((n+2:ℕ):ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast (by omega : n+2 ≤ n+3)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep hθ.le) hlog
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem quarter_chart_regular_fine_gain {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < N0 ∧ ∀ n : ℕ, N0 ≤ n+2 →
      let Δ := 1/(2:ℝ)^n
      let ρ := 1/(2:ℝ)^(n+3)
      let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
      ∀ s t : ℝ, κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 →
      ∀ P : Finset (Space 2), P.Nonempty →
        (∀ p ∈ P, |p 0| ≤ 1/4 ∧ |p 1| ≤ 1/4) →
        FiniteSeparatedAt (Δ^2) P → NormalizedFiniteBallBound (Δ^2) t K P →
        ((P.image (coarsePlanarRound ρ)).card:ℝ) ≤ K/Δ^t →
      ∀ V : Space 2 → Finset (Space 2),
        (∀ p ∈ P, (V p).Nonempty ∧ InBoundedLineChart (V p) ∧
          FiniteSeparatedAt (Δ^2) (V p) ∧ NormalizedFiniteBallBound (Δ^2) s K (V p) ∧
          ∀ l ∈ V p, |l 0| ≤ 1/2 ∧ TubeIncident (Δ^2) p l) →
        ¬ ((P.biUnion V).card:ℝ) ≤ K/(Δ^s)^4 := by
  obtain ⟨θ,N1,hθ,_,hN1,hgain⟩ := general_regular_fine_gain hκ hκ1
  obtain ⟨ε,N2,hε,hε1,_,hbudget⟩ := chart_gain_budget hθ
  refine ⟨ε,max N1 N2,hε,hε1,lt_of_lt_of_le hN1 (le_max_left _ _),?_⟩
  intro n hn
  dsimp only
  intro s t hs hs1 hgap ht P hP hPsmall hPsep hPball hPcover V hV hsmall
  let Δ := 1/(2:ℝ)^n
  let Δ' := 1/(2:ℝ)^(n+1)
  let ρ := 1/(2:ℝ)^(n+3)
  let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let E := Real.exp (θ*((n+3:ℕ):ℝ)*Real.log 2)
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ' : 0 < Δ' := by dsimp [Δ']; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hK : 0 < K := Real.exp_pos _
  have hK1 : 1 ≤ K := Real.one_le_exp_iff.mpr (by positivity)
  have hEK : 400*K ≤ E := hbudget n ((le_max_right _ _).trans hn)
  have hKE : K ≤ E := (by linarith only [hK] : K ≤ 400*K).trans hEK
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hsone : s ≤ 1 := by linarith only [hs1,hκ]
  have ht0 : 0 ≤ t := by linarith only [hs0,hgap,hκ]
  have h4s : (4:ℝ)^s ≤ 4 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num) hsone
  have h4t : (4:ℝ)^t ≤ 16 := by
    calc
      _ ≤ (4:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht
      _ = 16 := by norm_num
  have hKs : K*4^s ≤ E := (mul_le_mul_of_nonneg_left h4s hK.le).trans
    ((by linarith only [hK] : K*4 ≤ 400*K).trans hEK)
  have hKt : K*4^t ≤ E := (mul_le_mul_of_nonneg_left h4t hK.le).trans
    ((by linarith only [hK] : K*16 ≤ 400*K).trans hEK)
  have h25 : 25*K ≤ E := (by linarith only [hK] : 25*K ≤ 400*K).trans hEK
  have hΔeq : Δ' = Δ/2 := by dsimp [Δ',Δ]; rw [pow_succ]; ring
  have hδeq : Δ^2/4 = Δ'^2 := by rw [hΔeq]; ring
  have hρeq : 1/(2:ℝ)^((n+1)+3) = ρ/2 := by
    dsimp [ρ]
    rw [show (n+1)+3 = (n+3)+1 by omega,pow_succ]
    ring
  have hΔle : Δ' ≤ Δ := by rw [hΔeq]; linarith only [hΔ]
  have mono {δ u A B : ℝ} (hd : 0 ≤ δ) (hAB : A ≤ B) {F : Finset (Space 2)}
      (hb : NormalizedFiniteBallBound δ u A F) : NormalizedFiniteBallBound δ u B F := by
    intro z r hr hr1
    exact (hb z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (hd.trans hr) _)) (Nat.cast_nonneg _))
  have hPball' : NormalizedFiniteBallBound (Δ'^2) t E (P.image planarQuarter) := by
    rw [← hδeq]
    exact mono (by positivity) hKt (planarQuarter_regular (by positivity) ht0 hK1 P hPball)
  have hPcover' : (((P.image planarQuarter).image (coarsePlanarRound (ρ/2))).card:ℝ) ≤ E/Δ'^t := by
    calc
      _ ≤ 25*((P.image (coarsePlanarRound ρ)).card:ℝ) := planarQuarter_coarse_cover hρ P
      _ ≤ 25*(K/Δ^t) := mul_le_mul_of_nonneg_left hPcover (by norm_num)
      _ = (25*K)/Δ^t := by ring
      _ ≤ E/Δ'^t := by gcongr
  have hV' := quarterPencils_data (by positivity : 0 < Δ^2) hs0 hK1 P V hV
  refine hgain (n+1) (by omega) s t hs hs1 hgap ht (P.image planarQuarter) (hP.image _) ?_ ?_
    hPball' ?_ (quarterPencils V) ?_ ?_
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    rw [planarQuarter_apply,planarQuarter_apply,abs_div,abs_div]
    norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 4)]
    constructor <;> linarith only [(hPsmall p hp).1,(hPsmall p hp).2]
  · rw [← hδeq]
    exact planarQuarter_separated P hPsep
  · rw [hρeq]
    exact hPcover'
  · intro z hz
    obtain ⟨hne,hch,hsep,hball,hinc⟩ := hV' z hz
    rw [hδeq] at hsep hball hinc
    exact ⟨hne,hch,hsep,mono (by positivity) hKs hball,hinc⟩
  · rw [quarterPencils_union_card]
    exact hsmall.trans (by gcongr)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem bounded_chart_regular_fine_gain {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < N0 ∧ ∀ n : ℕ, N0 ≤ n+2 →
      let Δ := 1/(2:ℝ)^n
      let ρ := 1/(2:ℝ)^(n+3)
      let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
      ∀ s t : ℝ, κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 →
      ∀ P : Finset (Space 2), P.Nonempty →
        InBoundedLineChart P →
        FiniteSeparatedAt (Δ^2) P → NormalizedFiniteBallBound (Δ^2) t K P →
        ((P.image (coarsePlanarRound ρ)).card:ℝ) ≤ K/Δ^t →
      ∀ V : Space 2 → Finset (Space 2),
        (∀ p ∈ P, (V p).Nonempty ∧ InBoundedLineChart (V p) ∧
          FiniteSeparatedAt (Δ^2) (V p) ∧ NormalizedFiniteBallBound (Δ^2) s K (V p) ∧
          ∀ l ∈ V p, |l 0| ≤ 1/2 ∧ TubeIncident (Δ^2) p l) →
        ¬ ((P.biUnion V).card:ℝ) ≤ K/(Δ^s)^4 := by
  obtain ⟨θ,N1,hθ,_,hN1,hgain⟩ := quarter_chart_regular_fine_gain hκ hκ1
  obtain ⟨ε,N2,hε,hε1,_,hbudget⟩ := chart_gain_budget hθ
  refine ⟨ε,max N1 N2,hε,hε1,lt_of_lt_of_le hN1 (le_max_left _ _),?_⟩
  intro n hn
  dsimp only
  intro s t hs hs1 hgap ht P hP hPsmall hPsep hPball hPcover V hV hsmall
  let Δ := 1/(2:ℝ)^n
  let Δ' := 1/(2:ℝ)^(n+1)
  let ρ := 1/(2:ℝ)^(n+3)
  let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let E := Real.exp (θ*((n+3:ℕ):ℝ)*Real.log 2)
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ' : 0 < Δ' := by dsimp [Δ']; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hK : 0 < K := Real.exp_pos _
  have hK1 : 1 ≤ K := Real.one_le_exp_iff.mpr (by positivity)
  have hEK : 400*K ≤ E := hbudget n ((le_max_right _ _).trans hn)
  have hKE : K ≤ E := (by linarith only [hK] : K ≤ 400*K).trans hEK
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hsone : s ≤ 1 := by linarith only [hs1,hκ]
  have ht0 : 0 ≤ t := by linarith only [hs0,hgap,hκ]
  have h4s : (4:ℝ)^s ≤ 4 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num) hsone
  have h4t : (4:ℝ)^t ≤ 16 := by
    calc
      _ ≤ (4:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht
      _ = 16 := by norm_num
  have hKs : K*4^s ≤ E := (mul_le_mul_of_nonneg_left h4s hK.le).trans
    ((by linarith only [hK] : K*4 ≤ 400*K).trans hEK)
  have hKt : K*4^t ≤ E := (mul_le_mul_of_nonneg_left h4t hK.le).trans
    ((by linarith only [hK] : K*16 ≤ 400*K).trans hEK)
  have h25 : 25*K ≤ E := (by linarith only [hK] : 25*K ≤ 400*K).trans hEK
  have hΔeq : Δ' = Δ/2 := by dsimp [Δ',Δ]; rw [pow_succ]; ring
  have hδeq : Δ^2/4 = Δ'^2 := by rw [hΔeq]; ring
  have hρeq : 1/(2:ℝ)^((n+1)+3) = ρ/2 := by
    dsimp [ρ]
    rw [show (n+1)+3 = (n+3)+1 by omega,pow_succ]
    ring
  have hΔle : Δ' ≤ Δ := by rw [hΔeq]; linarith only [hΔ]
  have mono {δ u A B : ℝ} (hd : 0 ≤ δ) (hAB : A ≤ B) {F : Finset (Space 2)}
      (hb : NormalizedFiniteBallBound δ u A F) : NormalizedFiniteBallBound δ u B F := by
    intro z r hr hr1
    exact (hb z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (hd.trans hr) _)) (Nat.cast_nonneg _))
  have hPball' : NormalizedFiniteBallBound (Δ'^2) t E (P.image planarQuarter) := by
    rw [← hδeq]
    exact mono (by positivity) hKt (planarQuarter_regular (by positivity) ht0 hK1 P hPball)
  have hPcover' : (((P.image planarQuarter).image (coarsePlanarRound (ρ/2))).card:ℝ) ≤ E/Δ'^t := by
    calc
      _ ≤ 25*((P.image (coarsePlanarRound ρ)).card:ℝ) := planarQuarter_coarse_cover hρ P
      _ ≤ 25*(K/Δ^t) := mul_le_mul_of_nonneg_left hPcover (by norm_num)
      _ = (25*K)/Δ^t := by ring
      _ ≤ E/Δ'^t := by gcongr
  have hV' := quarterPencils_data (by positivity : 0 < Δ^2) hs0 hK1 P V hV
  refine hgain (n+1) (by omega) s t hs hs1 hgap ht (P.image planarQuarter) (hP.image _) ?_ ?_
    hPball' ?_ (quarterPencils V) ?_ ?_
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    rw [planarQuarter_apply,planarQuarter_apply,abs_div,abs_div]
    norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 4)]
    constructor <;> linarith only [(hPsmall p hp).1,(hPsmall p hp).2]
  · rw [← hδeq]
    exact planarQuarter_separated P hPsep
  · rw [hρeq]
    exact hPcover'
  · intro z hz
    obtain ⟨hne,hch,hsep,hball,hinc⟩ := hV' z hz
    rw [hδeq] at hsep hball hinc
    exact ⟨hne,hch,hsep,mono (by positivity) hKs hball,hinc⟩
  · rw [quarterPencils_union_card]
    exact hsmall.trans (by gcongr)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem interpolated_pencil_normalized (N : ℕ) {s t u θ K m R : ℝ}
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hut : u < t) (hK : 1 ≤ K)
    (hm : 0 < m) (hR : 0 ≤ R) (hθ : 0 < θ) (hθ1 : θ < 1)
    (he : s*θ+2*(1-θ) = u)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPchart : InBoundedLineChart P)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t K P)
    (hT : ∀ x ∈ P, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ R*m ∧
      InBoundedLineChart (T x) ∧ FiniteSeparatedAt (1/(2:ℝ)^N) (T x) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^N) s K (T x) ∧
      ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^N) x l) :
    m*m^(1-θ) ≤ ((P.biUnion T).card:ℝ)*
      (((K*(80*(1/(2:ℝ)^N))^s*R)^θ*(25921:ℝ)^(1-θ))*
        (1+K*planarPotentialConstant u t)) := by
  have hb := planar_interpolated_incidence N hs hu hut hK hm.le hθ hθ1 he
    P T hP hPchart hPball hT
  have heq : (K*(80*(1/(2:ℝ)^N))^s*(R*m))^θ =
      (K*(80*(1/(2:ℝ)^N))^s*R)^θ*m^θ := by
    rw [← mul_assoc,Real.mul_rpow (by positivity) hm.le]
  rw [heq] at hb
  have hmexp : m^(1-θ)*m^θ = m := by
    rw [← Real.rpow_add hm]
    norm_num
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hm θ)).1
  convert hb using 1
  · rfl
  · rw [mul_assoc,hmexp,pow_two]
  · ring
theorem large_pencil_growth (N : ℕ) {κ s t K m : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) (hs : 0 ≤ s) (hs1 : s ≤ 1-8*κ)
    (hgap : 2*κ ≤ t-s) (hK : 1 ≤ K) (hm : 0 < m)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPchart : InBoundedLineChart P)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t K P)
    (hT : ∀ x ∈ P, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ K*m ∧
      InBoundedLineChart (T x) ∧ FiniteSeparatedAt (1/(2:ℝ)^N) (T x) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^N) s K (T x) ∧
      ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^N) x l) :
    m*m^(κ/2) ≤ ((P.biUnion T).card:ℝ)*
      ((80*25921*(1+projectionGapConstant κ))*K^3*
        (1/(2:ℝ)^N)^(s*(1-κ/2))) := by
  let θ := 1-κ/2
  let u := s*θ+2*(1-θ)
  have hθ : 0 < θ := by dsimp [θ]; linarith only [hκ1]
  have hθ1 : θ < 1 := by dsimp [θ]; linarith only [hκ]
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hugap : κ ≤ t-u := by
    dsimp [u,θ]
    nlinarith only [hgap,mul_nonneg hs hκ.le]
  have hu1 : u ≤ 1 := by
    dsimp [u,θ]
    nlinarith only [hs1,hκ,mul_nonneg hs hκ.le]
  have hut : u < t := by linarith only [hugap,hκ]
  have hb := interpolated_pencil_normalized N hs hu hut hK hm
    (zero_le_one.trans hK) hθ hθ1 rfl P T hP hPchart hPball hT
  have hH := projectionGapConstant_pos hκ
  have hpot := planarPotentialConstant_gap hκ hu1 hugap
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hδ : 0 < 1/(2:ℝ)^N := by positivity
  have h80 : (80:ℝ)^s ≤ 80 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show s ≤ 1 by linarith only [hs1,hκ])).trans
    norm_num
  have hKθ : (K*K)^θ ≤ K^2 := by
    simpa only [Real.rpow_one,pow_two] using
      Real.rpow_le_rpow_of_exponent_le (show 1 ≤ K*K by nlinarith only [hK]) hθ1.le
  have h80θ : ((80:ℝ)^s)^θ ≤ 80 := by
    calc
      _ ≤ (80:ℝ)^θ := Real.rpow_le_rpow (by positivity) h80 hθ.le
      _ ≤ 80 := by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 80) hθ1.le
  have hB : (25921:ℝ)^(1-θ) ≤ 25921 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 25921) (show 1-θ ≤ 1 by linarith only [hθ])
  have hker : (K*(80*(1/(2:ℝ)^N))^s*K)^θ ≤
      80*K^2*(1/(2:ℝ)^N)^(s*θ) := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 80) hδ.le]
    rw [show K*((80:ℝ)^s*(1/(2:ℝ)^N)^s)*K =
      ((K*K)*(80:ℝ)^s)*(1/(2:ℝ)^N)^s by ring,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hδ.le]
    calc
      _ ≤ K^2*80*(1/(2:ℝ)^N)^(s*θ) := by gcongr
      _ = _ := by ring
  have hpotbound : 1+K*planarPotentialConstant u t ≤ K*(1+projectionGapConstant κ) := by
    nlinarith only [mul_le_mul_of_nonneg_left hpot hK0.le,hK]
  have hbound : ((K*(80*(1/(2:ℝ)^N))^s*K)^θ*(25921:ℝ)^(1-θ))*
      (1+K*planarPotentialConstant u t) ≤
        (80*25921*(1+projectionGapConstant κ))*K^3*(1/(2:ℝ)^N)^(s*θ) := by
    calc
      _ ≤ (80*K^2*(1/(2:ℝ)^N)^(s*θ))*25921*(K*(1+projectionGapConstant κ)) := by
        apply mul_le_mul
        · exact mul_le_mul hker hB (by positivity) (by positivity)
        · exact hpotbound
        · have hp := planarPotentialConstant_pos hut; positivity
        · positivity
      _ = _ := by ring
  have hexp : 1-θ = κ/2 := by dsimp [θ]; ring
  rw [hexp] at hb hbound
  exact hb.trans (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem normalized_regular_gain_budget {κ θ A : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) (hθ : 0 < θ) (hA : 0 ≤ A) :
    ∃ ε γ η : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < γ ∧ 0 < η ∧ 0 < N0 ∧
      γ*(κ/2) = 4*η ∧ ∀ n : ℕ, N0 ≤ n+2 →
        let δ := 1/(2:ℝ)^(2*n)
        let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
        let E := Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2)
        K ≤ E ∧ δ^(-(γ+η)) ≤ E ∧ 2*A*K^3 ≤ δ^(-3*η) := by
  let γ := θ/8
  let η := γ*κ/8
  let ε := min (min θ 1) (η/20)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hε : 0 < ε := lt_min (lt_min hθ zero_lt_one) (by positivity)
  have hεθ : ε ≤ θ := (min_le_left _ _).trans (min_le_left _ _)
  have hεsmall : 3*ε ≤ η := by
    have he : ε ≤ η/20 := min_le_right _ _
    linarith only [he,hη]
  have hηlow : γ+η ≤ θ/2 := by
    dsimp [γ,η]
    nlinarith only [hκ1,hθ]
  obtain ⟨N1,hN1,hconst⟩ := dyadic_quadratic_loss hη (show 0 ≤ 2*A by positivity)
  refine ⟨ε,γ,η,max 4 N1,hε,(min_le_left _ _).trans (min_le_right _ _),hγ,hη,
    lt_of_lt_of_le (by norm_num : 0 < 4) (le_max_left _ _),?_,?_⟩
  · dsimp [η]
    ring
  intro n hn
  dsimp only
  have hn1 : 1 ≤ n := by have := (le_max_left 4 N1).trans hn; omega
  have hnR : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hmR : 0 ≤ ((n+2:ℕ):ℝ) := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hK : Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2) ≤
      Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2) := by gcongr
  have hE : (1/(2:ℝ)^(2*n))^(-(γ+η)) ≤
      Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2) := by
    rw [show (1/(2:ℝ)^(2*n)) = (1/(2:ℝ))^(2*n) by rw [div_pow,one_pow],half_power_rpow_exp]
    apply Real.exp_le_exp.mpr
    push_cast
    have hg := mul_le_mul_of_nonneg_right hηlow (show 0 ≤ 2*(n:ℝ) by positivity)
    apply mul_le_mul_of_nonneg_right _ hlog
    nlinarith only [hg,hθ]
  refine ⟨hK,hE,?_⟩
  have hfixed : 2*A ≤ Real.exp (η*((n+2:ℕ):ℝ)*Real.log 2) := by
    apply le_trans _ (hconst (n+2) ((le_max_right _ _).trans hn))
    have hsq : (1:ℝ) ≤ (((n+2:ℕ):ℝ)+1)^2 := one_le_pow₀ (by linarith only [hmR])
    nlinarith only [hsq,hA]
  have hexp : (Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2))^3 =
      Real.exp ((3*ε)*((n+2:ℕ):ℝ)*Real.log 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp]
  calc
    _ ≤ Real.exp (η*((n+2:ℕ):ℝ)*Real.log 2)*
        Real.exp (η*((n+2:ℕ):ℝ)*Real.log 2) := by
      apply mul_le_mul hfixed _ (Real.exp_pos _).le (Real.exp_pos _).le
      gcongr
    _ = Real.exp ((2*η)*((n+2:ℕ):ℝ)*Real.log 2) := by
      rw [← Real.exp_add]; congr 1; ring
    _ ≤ (1/(2:ℝ)^(2*n))^(-3*η) := by
      rw [show (1/(2:ℝ)^(2*n)) = (1/(2:ℝ))^(2*n) by rw [div_pow,one_pow],half_power_rpow_exp]
      apply Real.exp_le_exp.mpr
      push_cast
      apply mul_le_mul_of_nonneg_right _ hlog
      have hnR1 : (1:ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith only [mul_nonneg hη.le (sub_nonneg.mpr hnR1)]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem small_pencil_gain_bound {δ Δ s γ η E m : ℝ} (hδ : 0 < δ)
    (hΔ : 0 < Δ) (he : δ = Δ^2)
    (hbudget : δ^(-(γ+η)) ≤ E) (hm : m ≤ 1/δ^(s+γ)) :
    m/δ^(s+η) ≤ E/(Δ^s)^4 := by
  have hden : (Δ^s)^4 = δ^(2*s) := by
    rw [he,← Real.rpow_mul_natCast hΔ.le s 4,← Real.rpow_natCast_mul hΔ.le 2 (2*s)]
    norm_num only [Nat.cast_ofNat]
    congr 1
    ring
  have hinv (a : ℝ) : 1/δ^a = δ^(-a) := by
    rw [Real.rpow_neg hδ.le,one_div]
  calc
    _ ≤ (1/δ^(s+γ))/δ^(s+η) := div_le_div_of_nonneg_right hm (by positivity)
    _ = δ^(-(γ+η))/δ^(2*s) := by
      rw [div_eq_mul_one_div,hinv,hinv,div_eq_mul_one_div,hinv,
        ← Real.rpow_add hδ,← Real.rpow_add hδ]
      congr 1
      ring
    _ ≤ E/δ^(2*s) := div_le_div_of_nonneg_right hbudget (by positivity)
    _ = _ := by rw [hden]
theorem large_pencil_gain_contradiction {δ κ s γ η A K m U : ℝ}
    (hδ : 0 < δ) (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hK : 0 ≤ K) (hm : 0 < m)
    (hrel : γ*(κ/2) = 4*η) (hbudget : 2*A*K^3 ≤ δ^(-3*η))
    (hlarge : 1/δ^(s+γ) ≤ m)
    (hgrowth : m*m^(κ/2) ≤ U*(A*K^3*δ^(s*(1-κ/2)))) :
    ¬ U ≤ m/δ^(s+η) := by
  intro hsmall
  have hcost : A*K^3*δ^(s*(1-κ/2))/δ^(s+η) ≤
      (1/2)*δ^(-(s+γ)*(κ/2)) := by
    calc
      _ = (A*K^3)*δ^(s*(1-κ/2)-(s+η)) := by
        rw [Real.rpow_sub hδ]
        ring
      _ ≤ (δ^(-3*η)/2)*δ^(s*(1-κ/2)-(s+η)) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hbudget]) (by positivity)
      _ = (1/2)*δ^(-3*η+(s*(1-κ/2)-(s+η))) := by
        rw [Real.rpow_add hδ]
        ring
      _ = _ := by congr 2; nlinarith only [hrel]
  have hgrowth' : m^(κ/2) ≤ A*K^3*δ^(s*(1-κ/2))/δ^(s+η) := by
    apply (mul_le_mul_iff_right₀ hm).1
    calc
      _ ≤ U*(A*K^3*δ^(s*(1-κ/2))) := hgrowth
      _ ≤ (m/δ^(s+η))*(A*K^3*δ^(s*(1-κ/2))) := by
        exact mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := by ring
  have hlower : δ^(-(s+γ)*(κ/2)) ≤ m^(κ/2) := by
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ 1/δ^(s+γ)) hlarge
      (show 0 ≤ κ/2 by positivity)
    rw [one_div,← Real.rpow_neg hδ.le,← Real.rpow_mul hδ.le] at hh
    exact hh
  have hpos : 0 < δ^(-(s+γ)*(κ/2)) := by positivity
  linarith only [hlower,hgrowth'.trans hcost,hpos]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem normalized_regular_fine_gain {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) :
    ∃ ε η : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < η ∧ 0 < N0 ∧
      ∀ n : ℕ, N0 ≤ n+2 →
        let Δ := 1/(2:ℝ)^n
        let δ := 1/(2:ℝ)^(2*n)
        let ρ := 1/(2:ℝ)^(n+3)
        let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
        ∀ s t m : ℝ, κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 → 0 < m →
        ∀ P : Finset (Space 2), P.Nonempty → InBoundedLineChart P →
          FiniteSeparatedAt δ P → NormalizedFiniteBallBound δ t K P →
          ((P.image (coarsePlanarRound ρ)).card:ℝ) ≤ K/Δ^t →
        ∀ V : Space 2 → Finset (Space 2),
          (∀ p ∈ P, m ≤ ((V p).card:ℝ) ∧ ((V p).card:ℝ) ≤ K*m ∧
            InBoundedLineChart (V p) ∧ FiniteSeparatedAt δ (V p) ∧
            NormalizedFiniteBallBound δ s K (V p) ∧
            ∀ l ∈ V p, |l 0| ≤ 1/2 ∧ TubeIncident δ p l) →
          ¬ ((P.biUnion V).card:ℝ) ≤ m/δ^(s+η) := by
  obtain ⟨θ,N1,hθ,_,hN1,hgain⟩ := bounded_chart_regular_fine_gain hκ hκ1
  let A := 80*25921*(1+projectionGapConstant κ)
  have hA : 0 ≤ A := by
    have hh := projectionGapConstant_pos hκ
    dsimp [A]
    positivity
  obtain ⟨ε,γ,η,N2,hε,hε1,_,hη,hN2,hrel,hbudget⟩ :=
    normalized_regular_gain_budget hκ hκ1 hθ hA
  refine ⟨ε,η,max N1 N2,hε,hε1,hη,lt_of_lt_of_le hN1 (le_max_left _ _),?_⟩
  intro n hn
  dsimp only
  intro s t m hs hs1 hgap ht hm P hP hPchart hPsep hPball hPcover V hV hsmall
  let Δ := 1/(2:ℝ)^n
  let δ := 1/(2:ℝ)^(2*n)
  let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let E := Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hδeq : δ = Δ^2 := by
    dsimp [δ,Δ]
    rw [show 2*n = n*2 by omega,pow_mul,div_pow,one_pow]
  have hK : 1 ≤ K := Real.one_le_exp_iff.mpr (by positivity)
  obtain ⟨hKE,hEpower,hcost⟩ := hbudget n ((le_max_right _ _).trans hn)
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have mono {u : ℝ} {F : Finset (Space 2)} (hb : NormalizedFiniteBallBound δ u K F) :
      NormalizedFiniteBallBound δ u E F := by
    intro z r hr hr1
    exact (hb z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKE (Real.rpow_nonneg (hδ.le.trans hr) _)) (Nat.cast_nonneg _))
  by_cases hmSmall : m ≤ 1/δ^(s+γ)
  · have hsmall' : ((P.biUnion V).card:ℝ) ≤ E/(Δ^s)^4 :=
      hsmall.trans (small_pencil_gain_bound hδ hΔ hδeq hEpower hmSmall)
    refine hgain n ((le_max_left _ _).trans hn) s t hs hs1 hgap ht P hP hPchart
      ?_ ?_ ?_ V ?_ hsmall'
    · rw [← hδeq]
      exact hPsep
    · rw [← hδeq]
      exact mono hPball
    · exact hPcover.trans (div_le_div_of_nonneg_right hKE (by positivity))
    · intro p hp
      have hv := hV p hp
      refine ⟨Finset.card_pos.mp (Nat.cast_pos.mp (hm.trans_le hv.1)),hv.2.2.1,?_,?_,?_⟩
      · rw [← hδeq]
        exact hv.2.2.2.1
      · rw [← hδeq]
        exact mono hv.2.2.2.2.1
      · rw [← hδeq]
        exact hv.2.2.2.2.2
  · have hlarge := large_pencil_growth (2*n) hκ hκ1 hs0 hs1 hgap hK hm
      P V hP hPchart hPball (fun p hp => by
        have hv := hV p hp
        exact ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,hv.2.2.2.2.1,
          fun l hl => (hv.2.2.2.2.2 l hl).2⟩)
    exact large_pencil_gain_contradiction hδ hκ.le hA (zero_le_one.trans hK) hm
      hrel hcost (le_of_lt (lt_of_not_ge hmSmall)) hlarge hsmall
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem planarSquash_leftInverse : Function.LeftInverse planarUnsquash planarSquash := by
  intro p
  ext i
  fin_cases i <;> simp [planarSquash,planarUnsquash,rowPoint] <;> ring
theorem planarSquash_rightInverse : Function.RightInverse planarUnsquash planarSquash := by
  intro p
  ext i
  fin_cases i <;> simp [planarSquash,planarUnsquash,rowPoint]
theorem planarSquash_injective : Function.Injective planarSquash :=
  planarSquash_leftInverse.injective
theorem planarSquash_dist_bounds (p q : Space 2) :
    dist (planarSquash p) (planarSquash q) ≤ dist p q/4 ∧
      dist p q ≤ 16*dist (planarSquash p) (planarSquash q) := by
  have h := EuclideanSpace.dist_sq_eq p q
  have h' := EuclideanSpace.dist_sq_eq (planarSquash p) (planarSquash q)
  simp only [Fin.sum_univ_two,Real.dist_eq,sq_abs] at h h'
  change dist (planarSquash p) (planarSquash q)^2 =
    (p 0/4-q 0/4)^2+(p 1/16-q 1/16)^2 at h'
  constructor <;> nlinarith [sq_nonneg (p 0-q 0),sq_nonneg (p 1-q 1),
    dist_nonneg (x := p) (y := q),dist_nonneg (x := planarSquash p) (y := planarSquash q)]
theorem planarSquash_separated {δ : ℝ} (P : Finset (Space 2))
    (hP : FiniteSeparatedAt (4*δ) P) :
    FiniteSeparatedAt (δ/4) (P.image planarSquash) := by
  intro x hx y hy hxy
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
  have hs := hP p hp q hq (fun he => hxy (congrArg planarSquash he))
  linarith only [hs,(planarSquash_dist_bounds p q).2]
theorem planarSquash_chart (P : Finset (Space 2)) (hP : InBoundedLineChart P) :
    InBoundedLineChart (P.image planarSquash) := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  change |p 0/4| ≤ 1 ∧ |p 1/16| ≤ 1
  rw [abs_div,abs_div]
  norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 4),abs_of_pos (by norm_num : (0:ℝ) < 16)]
  constructor <;> linarith only [(hP p hp).1,(hP p hp).2]
theorem planarSquash_slope {p : Space 2} (hp : |p 0| ≤ 1) :
    |planarSquash p 0| ≤ 1/2 := by
  change |p 0/4| ≤ 1/2
  rw [abs_div]
  norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith only [hp]
theorem planarSquash_incident {δ : ℝ} (hδ : 0 ≤ δ) {p l : Space 2}
    (h : TubeIncident δ p l) : TubeIncident (δ/4) (planarSquash p) (planarSquash l) := by
  have hd : 0 < Real.sqrt (1+(l 0)^2) := Real.sqrt_pos.2 (by positivity)
  have hd' : 0 < Real.sqrt (1+(l 0/4)^2) := Real.sqrt_pos.2 (by positivity)
  have hb : Real.sqrt (1+(l 0)^2) ≤ 4*Real.sqrt (1+(l 0/4)^2) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1+(l 0)^2 by positivity),
      Real.sq_sqrt (show 0 ≤ 1+(l 0/4)^2 by positivity)]
  have hh := (div_le_iff₀ hd).1 h
  change |p 1/16-(l 0/4)*(p 0/4)-l 1/16|/Real.sqrt (1+(l 0/4)^2) ≤ δ/4
  rw [show p 1/16-(l 0/4)*(p 0/4)-l 1/16 = (p 1-l 0*p 0-l 1)/16 by ring,
    abs_div,abs_of_pos (by norm_num : (0:ℝ) < 16)]
  apply (div_le_iff₀ hd').2
  nlinarith only [hh,mul_le_mul_of_nonneg_left hb hδ]
theorem planarSquash_regular {δ s K : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) (hK : 1 ≤ K)
    (P : Finset (Space 2)) (hP : NormalizedFiniteBallBound δ s K P) :
    NormalizedFiniteBallBound (δ/4) s (K*16^s) (P.image planarSquash) := by
  intro z r hr _
  have hr0 : 0 < r := (by linarith : 0 < δ/4).trans_le hr
  have hsub : (P.image planarSquash).filter (fun p => dist p z ≤ r) ⊆
      (P.filter (fun p => dist p (planarUnsquash z) ≤ 16*r)).image planarSquash := by
    intro p hp
    obtain ⟨hp,hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,?_⟩,rfl⟩
    have hh := (planarSquash_dist_bounds x (planarUnsquash z)).2
    rw [planarSquash_rightInverse z] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hpr (by norm_num))
  have hc : (((P.image planarSquash).filter (fun p => dist p z ≤ r)).card:ℝ) ≤
      ((P.filter (fun p => dist p (planarUnsquash z) ≤ 16*r)).card:ℝ) :=
    Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_image_le)
  have hb := normalized_ball_bound_all_radii hs hK hP (planarUnsquash z) (16*r)
    (by linarith only [hr,hδ])
  rw [Finset.card_image_of_injective _ planarSquash_injective]
  calc
    _ ≤ ((P.filter (fun p => dist p (planarUnsquash z) ≤ 16*r)).card:ℝ) := hc
    _ ≤ K*(16*r)^s*(P.card:ℝ) := hb
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 16) hr0.le]; ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped BigOperators
theorem planarSquash_coarse_cover {ρ : ℝ} (hρ : 0 < ρ) (P : Finset (Space 2)) :
    (((P.image planarSquash).image (coarsePlanarRound (ρ/2))).card:ℝ) ≤
      25*((P.image (coarsePlanarRound ρ)).card:ℝ) := by
  let C := P.image (coarsePlanarRound ρ)
  let S := fun c => P.filter fun p => coarsePlanarRound ρ p = c
  let A := fun c => ((S c).image planarSquash).image (coarsePlanarRound (ρ/2))
  have hρ' : 0 < ρ/2 := by positivity
  have hA (c : Space 2) (_hc : c ∈ C) : ((A c).card:ℝ) ≤ 25 := by
    have hwithin : ∀ z ∈ A c, dist z (planarSquash c) ≤ 2*(ρ/2) := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
      have hpc := (Finset.mem_filter.mp hp).2
      have hd := coarsePlanarRound_near hρ p
      rw [hpc] at hd
      have hsq : dist (planarSquash p) (planarSquash c) ≤ ρ/4 :=
        (planarSquash_dist_bounds p c).1.trans (div_le_div_of_nonneg_right hd (by norm_num))
      have hnear := coarsePlanarRound_near hρ' (planarSquash p)
      rw [dist_comm] at hnear
      have htri := dist_triangle (coarsePlanarRound (ρ/2) (planarSquash p))
        (planarSquash p) (planarSquash c)
      linarith only [hnear,htri,hsq,hρ]
    have hh := separated_ball_card (A c) (planarSquash c) hρ'
      (r := 2*(ρ/2)) (by positivity)
      (coarsePlanarRound_separated hρ' ((S c).image planarSquash)) hwithin
    have he : (2*(2*(ρ/2))/(ρ/2)+1)^2 = (25:ℝ) := by field_simp; ring
    rwa [he] at hh
  have hcover : (P.image planarSquash).image (coarsePlanarRound (ρ/2)) ⊆ C.biUnion A := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_biUnion.mpr ⟨coarsePlanarRound ρ p,Finset.mem_image_of_mem _ hp,?_⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp,rfl⟩))
  calc
    _ ≤ ((C.biUnion A).card:ℝ) := Nat.cast_le.mpr (Finset.card_le_card hcover)
    _ ≤ ∑ c ∈ C, ((A c).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ C, (25:ℝ) := Finset.sum_le_sum hA
    _ = _ := by simp; ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem quadruple_separated_subset {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (Space 2)) (hS : S.Nonempty) (hsep : FiniteSeparatedAt δ S) :
    ∃ P ⊆ S, P.Nonempty ∧ FiniteSeparatedAt (4*δ) P ∧ (S.card:ℝ) ≤ 81*(P.card:ℝ) := by
  obtain ⟨P,hPS,hPsep,hcover⟩ := exists_separated_cover S (show 0 ≤ 4*δ by positivity)
  have hP : P.Nonempty := by
    obtain ⟨x,hx⟩ := hS
    obtain ⟨y,hy,_⟩ := hcover x hx
    exact ⟨y,hy⟩
  refine ⟨P,hPS,hP,hPsep,?_⟩
  have hc : ∀ y ∈ P, ((S.filter fun x => dist x y ≤ 4*δ).card:ℝ) ≤ 81 := by
    intro y _
    have hh := separated_ball_card (S.filter fun x => dist x y ≤ 4*δ) y hδ
      (show 0 ≤ 4*δ by positivity)
      (fun x hx z hz hne => hsep x (Finset.mem_filter.mp hx).1 z (Finset.mem_filter.mp hz).1 hne)
      (fun x hx => (Finset.mem_filter.mp hx).2)
    have he : 2*(4*δ)/δ+1 = (9:ℝ) := by field_simp; ring
    rw [he] at hh
    norm_num only [Nat.cast_ofNat,show (9:ℝ)^2 = 81 by norm_num] at hh
    exact hh
  simpa only [mul_comm] using selected_points_card_lower S id P hcover hc
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem squashedPencils_at (V : Space 2 → Finset (Space 2)) (p : Space 2) :
    squashedPencils V (planarSquash p) = (V p).image planarSquash := by
  rw [squashedPencils,planarSquash_leftInverse]
theorem squashedPencils_union (P : Finset (Space 2)) (V : Space 2 → Finset (Space 2)) :
    (P.image planarSquash).biUnion (squashedPencils V) = (P.biUnion V).image planarSquash := by
  ext l
  constructor
  · intro hl
    obtain ⟨z,hz,hl⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    rw [squashedPencils_at] at hl
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨p,hp,ha⟩)
  · intro hl
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨p,hp,ha⟩ := Finset.mem_biUnion.mp ha
    refine Finset.mem_biUnion.mpr ⟨planarSquash p,Finset.mem_image_of_mem _ hp,?_⟩
    rw [squashedPencils_at]
    exact Finset.mem_image_of_mem _ ha
theorem squashedPencils_union_card (P : Finset (Space 2)) (V : Space 2 → Finset (Space 2)) :
    ((P.image planarSquash).biUnion (squashedPencils V)).card = (P.biUnion V).card := by
  rw [squashedPencils_union,Finset.card_image_of_injective _ planarSquash_injective]
theorem squashed_pencil_configuration {δ s t K m M : ℝ}
    (hδ : 0 < δ) (hs : 0 ≤ s) (hs2 : s ≤ 2) (ht : 0 ≤ t) (ht2 : t ≤ 2)
    (hK : 1 ≤ K) (hm : 0 < m)
    (P : Finset (Space 2)) (V : Space 2 → Finset (Space 2))
    (hP : P.Nonempty) (hPchart : InBoundedLineChart P) (hPsep : FiniteSeparatedAt δ P)
    (hPball : NormalizedFiniteBallBound δ t K P)
    (hV : ∀ p ∈ P, m ≤ ((V p).card:ℝ) ∧ ((V p).card:ℝ) ≤ M ∧
      InBoundedLineChart (V p) ∧ FiniteSeparatedAt δ (V p) ∧
      NormalizedFiniteBallBound δ s K (V p) ∧ ∀ l ∈ V p, TubeIncident δ p l) :
    ∃ R ⊆ P, R.Nonempty ∧ (P.card:ℝ) ≤ 81*(R.card:ℝ) ∧
      let Q := R.image planarSquash
      InBoundedLineChart Q ∧ FiniteSeparatedAt (δ/4) Q ∧
      NormalizedFiniteBallBound (δ/4) t (20736*K) Q ∧
      ∃ W : Space 2 → Finset (Space 2),
        (∀ p ∈ R, W p ⊆ V p) ∧
        (∀ q ∈ Q, m/81 ≤ ((squashedPencils W q).card:ℝ) ∧
          ((squashedPencils W q).card:ℝ) ≤ M ∧
          InBoundedLineChart (squashedPencils W q) ∧
          FiniteSeparatedAt (δ/4) (squashedPencils W q) ∧
          NormalizedFiniteBallBound (δ/4) s (20736*K) (squashedPencils W q) ∧
          ∀ l ∈ squashedPencils W q, |l 0| ≤ 1/2 ∧ TubeIncident (δ/4) q l) ∧
        (((Q.biUnion (squashedPencils W)).card:ℝ) ≤ ((P.biUnion V).card:ℝ)) := by
  obtain ⟨R,hRP,hR,hRsep,hRcard⟩ := quadruple_separated_subset hδ P hP hPsep
  have hselect : ∀ p, ∃ S : Finset (Space 2), p ∈ R →
      S ⊆ V p ∧ S.Nonempty ∧ FiniteSeparatedAt (4*δ) S ∧ ((V p).card:ℝ) ≤ 81*(S.card:ℝ) := by
    intro p
    by_cases hp : p ∈ R
    · have hv := hV p (hRP hp)
      have hn : (V p).Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (hm.trans_le hv.1))
      obtain ⟨S,hS⟩ := quadruple_separated_subset hδ (V p) hn hv.2.2.2.1
      exact ⟨S,fun _ => hS⟩
    · exact ⟨∅,fun h => False.elim (hp h)⟩
  choose W hW using hselect
  have h81 : 1 ≤ K*81 := by linarith only [hK]
  have hpow (u : ℝ) (hu : u ≤ 2) : (K*81)*(16:ℝ)^u ≤ 20736*K := by
    have hh : (16:ℝ)^u ≤ 256 := by
      calc
        _ ≤ (16:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hu
        _ = 256 := by norm_num
    nlinarith only [mul_le_mul_of_nonneg_left hh (by linarith only [hK] : 0 ≤ K*81)]
  have mono {u A B : ℝ} {S : Finset (Space 2)} (hAB : A ≤ B)
      (hball : NormalizedFiniteBallBound (δ/4) u A S) :
      NormalizedFiniteBallBound (δ/4) u B S := by
    intro z r hr hr1
    exact (hball z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (by linarith only [hr,hδ]) _))
        (Nat.cast_nonneg _))
  refine ⟨R,hRP,hR,hRcard,planarSquash_chart R (fun p hp => hPchart p (hRP hp)),
    planarSquash_separated R hRsep,?_,W,(fun p hp => (hW p hp).1),?_,?_⟩
  · exact mono (hpow t ht2) (planarSquash_regular hδ ht h81 R
      (normalized_finite_ball_bound_subset hδ.le (zero_le_one.trans hK) hRP hRcard hPball))
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    rw [squashedPencils_at,Finset.card_image_of_injective _ planarSquash_injective]
    obtain ⟨hWV,hWne,hWsep,hWcard⟩ := hW p hp
    have hv := hV p (hRP hp)
    refine ⟨?_,?_,planarSquash_chart (W p) (fun l hl => hv.2.2.1 l (hWV hl)),
      planarSquash_separated (W p) hWsep,?_,?_⟩
    · exact (div_le_iff₀ (by norm_num : (0:ℝ) < 81)).2 (by linarith only [hv.1,hWcard])
    · exact (Nat.cast_le.mpr (Finset.card_le_card hWV)).trans hv.2.1
    · exact mono (hpow s hs2) (planarSquash_regular hδ hs h81 (W p)
        (normalized_finite_ball_bound_subset hδ.le (zero_le_one.trans hK) hWV hWcard hv.2.2.2.2.1))
    · intro l hl
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
      exact ⟨planarSquash_slope (hv.2.2.1 a (hWV ha)).1,
        planarSquash_incident hδ.le (hv.2.2.2.2.2 a (hWV ha))⟩
  · rw [squashedPencils_union_card]
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro l hl
    obtain ⟨p,hp,hl⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨p,hRP hp,(hW p hp).1 hl⟩
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem squash_gain_budget {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < N0 ∧ ∀ n : ℕ, N0 ≤ n+2 →
      20736*Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2) ≤
        Real.exp (θ*((n+3:ℕ):ℝ)*Real.log 2) ∧
      81 ≤ (1/(2:ℝ)^(2*n))^(-η/2) := by
  let ε := min (θ/2) 1
  have hε : 0 < ε := lt_min (by positivity) zero_lt_one
  obtain ⟨N1,_,hconst⟩ := dyadic_quadratic_loss
    (lt_min (half_pos hθ) (half_pos hη)) (by norm_num : (0:ℝ) ≤ 20736)
  refine ⟨ε,max 4 N1,hε,min_le_right _ _,lt_of_lt_of_le (by norm_num : 0 < 4) (le_max_left _ _),?_⟩
  intro n hn
  have hn2 : 2 ≤ n := by have := (le_max_left 4 N1).trans hn; omega
  have hnR : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hmR : 0 ≤ ((n+2:ℕ):ℝ) := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hfixed : 20736 ≤ Real.exp ((min (θ/2) (η/2))*((n+2:ℕ):ℝ)*Real.log 2) := by
    apply le_trans _ (hconst (n+2) ((le_max_right _ _).trans hn))
    have hs : (1:ℝ) ≤ (((n+2:ℕ):ℝ)+1)^2 := one_le_pow₀ (by linarith only [hmR])
    nlinarith only [hs]
  have hfirst : 20736 ≤ Real.exp ((θ/2)*((n+2:ℕ):ℝ)*Real.log 2) := by
    apply hfixed.trans
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hmR) hlog
  have hsecond : 81 ≤ Real.exp ((η/2)*((n+2:ℕ):ℝ)*Real.log 2) := by
    apply (show (81:ℝ) ≤ 20736 by norm_num).trans (hfixed.trans _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hmR) hlog
  constructor
  · calc
      _ ≤ Real.exp ((θ/2)*((n+2:ℕ):ℝ)*Real.log 2)*
          Real.exp ((θ/2)*((n+2:ℕ):ℝ)*Real.log 2) := by
        apply mul_le_mul hfirst _ (Real.exp_pos _).le (Real.exp_pos _).le
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hmR) hlog
      _ = Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        gcongr
        norm_num
  · apply hsecond.trans
    rw [show (1/(2:ℝ)^(2*n)) = (1/(2:ℝ))^(2*n) by rw [div_pow,one_pow],half_power_rpow_exp]
    apply Real.exp_le_exp.mpr
    push_cast
    apply mul_le_mul_of_nonneg_right _ hlog
    have hnR2 : (2:ℝ) ≤ n := by exact_mod_cast hn2
    nlinarith only [mul_nonneg hη.le (sub_nonneg.mpr hnR2)]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem full_chart_regular_fine_gain {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) :
    ∃ ε η : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < η ∧ 0 < N0 ∧
      ∀ n : ℕ, N0 ≤ n+2 →
        let Δ := 1/(2:ℝ)^n
        let δ := 1/(2:ℝ)^(2*n)
        let ρ := 1/(2:ℝ)^(n+3)
        let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
        ∀ s t m : ℝ, κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 → 0 < m →
        ∀ P : Finset (Space 2), P.Nonempty → InBoundedLineChart P →
          FiniteSeparatedAt δ P → NormalizedFiniteBallBound δ t K P →
          ((P.image (coarsePlanarRound ρ)).card:ℝ) ≤ K/Δ^t →
        ∀ V : Space 2 → Finset (Space 2),
          (∀ p ∈ P, m ≤ ((V p).card:ℝ) ∧ ((V p).card:ℝ) ≤ K*m ∧
            InBoundedLineChart (V p) ∧ FiniteSeparatedAt δ (V p) ∧
            NormalizedFiniteBallBound δ s K (V p) ∧ ∀ l ∈ V p, TubeIncident δ p l) →
          ¬ ((P.biUnion V).card:ℝ) ≤ m/δ^(s+η) := by
  obtain ⟨θ,η,N1,hθ,_,hη,hN1,hgain⟩ := normalized_regular_fine_gain hκ hκ1
  obtain ⟨ε,N2,hε,hε1,_,hbudget⟩ := squash_gain_budget hθ hη
  refine ⟨ε,η/2,max N1 N2,hε,hε1,half_pos hη,lt_of_lt_of_le hN1 (le_max_left _ _),?_⟩
  intro n hn
  dsimp only
  intro s t m hs hs1 hgap ht hm P hP hPchart hPsep hPball hPcover V hV hsmall
  let Δ := 1/(2:ℝ)^n
  let δ := 1/(2:ℝ)^(2*n)
  let ρ := 1/(2:ℝ)^(n+3)
  let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let Δ' := 1/(2:ℝ)^(n+1)
  let E := Real.exp (θ*((n+3:ℕ):ℝ)*Real.log 2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ' : 0 < Δ' := by dsimp [Δ']; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hK : 1 ≤ K := Real.one_le_exp_iff.mpr (by positivity)
  have hK0 : 0 < K := Real.exp_pos _
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hs2 : s ≤ 2 := by linarith only [hs1,hκ]
  have ht0 : 0 ≤ t := by linarith only [hs0,hgap,hκ]
  obtain ⟨hKE,h81⟩ := hbudget n ((le_max_right _ _).trans hn)
  have hΔeq : Δ' = Δ/2 := by dsimp [Δ',Δ]; rw [pow_succ]; ring
  have hδeq : 1/(2:ℝ)^(2*(n+1)) = δ/4 := by
    dsimp [δ]
    rw [show 2*(n+1) = 2*n+2 by omega,pow_add]
    norm_num
    ring
  have hρeq : 1/(2:ℝ)^((n+1)+3) = ρ/2 := by
    dsimp [ρ]
    rw [show (n+1)+3 = (n+3)+1 by omega,pow_succ]
    ring
  obtain ⟨R,hRP,hR,_,hchart,hsep,hball,W,_,hdata,hunion⟩ :=
    squashed_pencil_configuration hδ hs0 hs2 ht0 ht hK hm P V hP hPchart hPsep hPball hV
  have h25 : 25*K ≤ E := (by linarith only [hK0] : 25*K ≤ 20736*K).trans hKE
  have h81K : 81*K ≤ E := (by linarith only [hK0] : 81*K ≤ 20736*K).trans hKE
  have mono {u : ℝ} {S : Finset (Space 2)}
      (hb : NormalizedFiniteBallBound (δ/4) u (20736*K) S) :
      NormalizedFiniteBallBound (δ/4) u E S := by
    intro z r hr hr1
    exact (hb z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKE (Real.rpow_nonneg (by linarith only [hr,hδ]) _))
        (Nat.cast_nonneg _))
  have hcover : ((((R.image planarSquash).image (coarsePlanarRound (ρ/2))).card:ℝ)) ≤ E/Δ'^t := by
    calc
      _ ≤ 25*((R.image (coarsePlanarRound ρ)).card:ℝ) := planarSquash_coarse_cover hρ R
      _ ≤ 25*((P.image (coarsePlanarRound ρ)).card:ℝ) := mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image hRP))) (by norm_num)
      _ ≤ 25*(K/Δ^t) := mul_le_mul_of_nonneg_left hPcover (by norm_num)
      _ = (25*K)/Δ^t := by ring
      _ ≤ E/Δ'^t := by
        gcongr
        rw [hΔeq]
        linarith only [hΔ]
  have hden : 81*(δ/4)^(s+η) ≤ δ^(s+η/2) := by
    calc
      _ ≤ 81*δ^(s+η) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith only [hδ]) (by linarith only [hs0,hη]))
        (by norm_num)
      _ ≤ δ^(-η/2)*δ^(s+η) := mul_le_mul_of_nonneg_right h81 (by positivity)
      _ = δ^(s+η/2) := by rw [← Real.rpow_add hδ]; congr 1; ring
  have hsize : m/δ^(s+η/2) ≤ (m/81)/(δ/4)^(s+η) := by
    calc
      _ ≤ m/(81*(δ/4)^(s+η)) := div_le_div_of_nonneg_left hm.le (by positivity) hden
      _ = _ := by ring
  refine hgain (n+1) (by have := (le_max_left N1 N2).trans hn; omega) s t (m/81) hs hs1 hgap ht
    (by positivity) (R.image planarSquash) (hR.image _) hchart ?_ ?_ ?_
      (squashedPencils W) ?_ ?_
  · rw [hδeq]
    exact hsep
  · rw [hδeq]
    convert mono hball using 1
  · rw [hρeq]
    convert hcover using 1
  · intro q hq
    obtain ⟨hlo,hhi,hch,hsp,hb,hinc⟩ := hdata q hq
    rw [hδeq]
    refine ⟨hlo,?_,hch,hsp,?_,hinc⟩
    · calc
        _ ≤ K*m := hhi
        _ = (81*K)*(m/81) := by ring
        _ ≤ E*(m/81) := mul_le_mul_of_nonneg_right h81K (by positivity)
    · convert mono hb using 1
  · rw [hδeq]
    exact hunion.trans (hsmall.trans hsize)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
section Parent
variable {N a₀ : ℕ} (hN : 0 < N)
    {L L' : Finset (CellPath 2)} (hL : L ⊆ cubePaths 2 N) (hL' : L' ⊆ cubePaths 2 N)
    (B : ℕ) (f g : CellPath 2 → List ℕ) (K : ℕ) (p q r₀ : CellPath 2)
    (hsub : classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q) ⊆
      prefixFiber (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)) a₀ r₀)
    {M : ℝ} (hM : 0 ≤ M)
    (hmass : ((prefixFiber (classLeaves L (blockLabel L N B f K)
      (blockLabel L N B f K p)) a₀ r₀).card:ℝ) ≤
        M*((classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).card:ℝ))
    (Q : DyadicCube 2) (hQ : Q.side = 1)
    {i j : ℕ} (hji : j ≤ i) (hi : i ≤ K) (ha₀ : a₀ ≤ blockDepth N B i) {p₀ : CellPath 2}
    (hp₀ : p₀ ∈ (classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).image
      (List.take (blockDepth N B i)))
include hN hL hL' hsub hM hmass hQ hji hi ha₀ hp₀ in
theorem blockClass_parent_quarter_normal_ratio {s A KL : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A)
    (hprofile : ∀ k, j ≤ k → k ≤ i → let F := blockLabel L N B f K
      s*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))-A ≤
        (N:ℝ)*(regularizedProfile L F N B K p (blockDepth N B k)-
          regularizedProfile L F N B K p (blockDepth N B i))) :
    let S := classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)
    let Z := quarterEndpointSet Q S (blockDepth N B i) (blockDepth N B j) p₀
    let D := blockDepth N B j-blockDepth N B i+2
    let C := (49*(((2:ℝ)^(i+j)*(2:ℝ)^A)*((2:ℝ)^B)^s)*4^s)*(M*(2:ℝ)^(2*i+2*j))
    let H := max 1 (max KL ((max 1 C)*4^s))
    ∀ m R : ℝ, 0 < m → ∀ T : Space 2 → Finset (Space 2),
      (∀ x ∈ Z, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ R*m ∧
        InBoundedLineChart (T x) ∧ NormalizedFiniteBallBound (1/(2:ℝ)^D) s KL (T x) ∧
        ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^D) x l) →
      (1/(2:ℝ)^D)^(-s) ≤
        (R*H*80^s*(1+H*planarCriticalConstant D s))*(((Z.biUnion T).card:ℝ)/m) := by
  obtain ⟨hne,_,_,_,hball⟩ := blockClass_parent_endpoint_ball hN hL hL' B f g K p q r₀
    hsub hM hmass Q hQ hji hi ha₀ hp₀ hs hA hprofile
  have hquarter := hne.image planarQuarter
  rw [← quarterEndpointSet_eq] at hquarter
  have hchart := (quarterEndpointSet_geometry Q hQ
    (classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q))
    ((Finset.filter_subset _ _).trans hL') (blockDepth_antitone N B hji)
    (Nat.sub_le _ _) p₀).2.1
  dsimp only
  intro m R hm T hT
  apply planar_critical_normalized_ratio _ hs (le_max_left _ _) hm _ T hquarter
  · intro x hx
    exact ⟨(hchart x hx).1.trans (by norm_num),(hchart x hx).2.trans (by norm_num)⟩
  · exact normalizedFiniteBallBound_mono_constant (by positivity)
      ((le_max_right _ _).trans (le_max_right _ _)) hball
  · intro x hx
    obtain ⟨hlo,hhi,hch,hb,hinc⟩ := hT x hx
    exact ⟨hlo,hhi,hch,normalizedFiniteBallBound_mono_constant (by positivity)
      ((le_max_left _ _).trans (le_max_right _ _)) hb,hinc⟩
include hN hL hsub hQ hji hi hp₀ in
theorem blockClass_parent_quarter_midscale_cover {n : ℕ} (hn : 3 ≤ n)
    (hlen : blockDepth N B j-blockDepth N B i = 2*n) {t A : ℝ} (ht : 0 ≤ t)
    (hprofile : ∀ k, j ≤ k → k ≤ i → let F := blockLabel L N B f K
      (N:ℝ)*(regularizedProfile L F N B K p (blockDepth N B k)-
        regularizedProfile L F N B K p (blockDepth N B i)) ≤
          t*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))+A) :
    let S := classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)
    let Z := quarterEndpointSet Q S (blockDepth N B i) (blockDepth N B j) p₀
    ((Z.image (coarsePlanarRound (1/(2:ℝ)^((n+1)+3)))).card:ℝ) ≤
      (25*(49*((2:ℝ)^i*(2:ℝ)^(t*((B:ℝ)+3)+A))))/(1/(2:ℝ)^(n+1))^t := by
  have hc := blockClass_retained_midscale_cover hN hL B f g K p q
    (hsub.trans (Finset.filter_subset _ _)) Q hQ hji hi hp₀ hn hlen ht hprofile
  dsimp only
  rw [quarterEndpointSet_eq]
  have he : 1/(2:ℝ)^((n+1)+3) = (1/(2:ℝ)^(n+3))/2 := by
    rw [show (n+1)+3 = (n+3)+1 by omega,pow_succ]; ring
  rw [he]
  calc
    _ ≤ 25*((blockEndpointSet Q _ _ _ p₀ |>.image
        (coarsePlanarRound (1/(2:ℝ)^(n+3)))).card:ℝ) :=
      planarQuarter_coarse_cover (by positivity) _
    _ ≤ 25*((49*((2:ℝ)^i*(2:ℝ)^(t*((B:ℝ)+3)+A)))/(1/(2:ℝ)^n)^t) :=
      mul_le_mul_of_nonneg_left hc (by norm_num)
    _ ≤ _ := by
      simp only [← mul_div_assoc]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      apply Real.rpow_le_rpow (by positivity) _ ht
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
end Parent
theorem blockClass_parent_quarter_good_gain {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) :
    ∃ ε η : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < η ∧ 0 < N0 ∧
    ∀ n : ℕ, N0 ≤ n+3 → ∀ s t m : ℝ,
      κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 → 0 < m →
    ∀ N a₀ : ℕ, 0 < N → ∀ L L' : Finset (CellPath 2),
      L ⊆ cubePaths 2 N → L' ⊆ cubePaths 2 N →
    ∀ (B : ℕ) (f g : CellPath 2 → List ℕ) (K : ℕ) (p q r₀ : CellPath 2),
      classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q) ⊆
        prefixFiber (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)) a₀ r₀ →
    ∀ M : ℝ, 0 ≤ M →
      ((prefixFiber (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p))
        a₀ r₀).card:ℝ) ≤
        M*((classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).card:ℝ) →
    ∀ Q : DyadicCube 2, Q.side = 1 → ∀ i j : ℕ, j ≤ i → i ≤ K → a₀ ≤ blockDepth N B i →
    ∀ p₀ ∈ (classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).image
      (List.take (blockDepth N B i)), blockDepth N B j-blockDepth N B i = 2*n →
    ∀ A : ℝ, 0 ≤ A →
      (∀ k, j ≤ k → k ≤ i → let F := blockLabel L N B f K
        let v := (N:ℝ)*(regularizedProfile L F N B K p (blockDepth N B k)-
          regularizedProfile L F N B K p (blockDepth N B i))
        t*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))-A ≤ v ∧
          v ≤ t*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))+A) →
      let E := Real.exp (ε*((n+3:ℕ):ℝ)*Real.log 2)
      (max 1 ((49*(((2:ℝ)^(i+j)*(2:ℝ)^A)*((2:ℝ)^B)^t)*4^t)*
        (M*(2:ℝ)^(2*i+2*j))))*4^t ≤ E →
      25*(49*((2:ℝ)^i*(2:ℝ)^(t*((B:ℝ)+3)+A))) ≤ E →
      let S := classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)
      let Z := quarterEndpointSet Q S (blockDepth N B i) (blockDepth N B j) p₀
      let δ := 1/(2:ℝ)^(2*n+2)
      ∀ V : Space 2 → Finset (Space 2),
        (∀ z ∈ Z, m ≤ ((V z).card:ℝ) ∧ ((V z).card:ℝ) ≤ E*m ∧
          InBoundedLineChart (V z) ∧ FiniteSeparatedAt δ (V z) ∧
          NormalizedFiniteBallBound δ s E (V z) ∧ ∀ l ∈ V z, TubeIncident δ z l) →
        ¬ ((Z.biUnion V).card:ℝ) ≤ m/δ^(s+η) := by
  obtain ⟨ε,η,N0,hε,hε1,hη,hN0,hgain⟩ := full_chart_regular_fine_gain hκ hκ1
  refine ⟨ε,η,max N0 6,hε,hε1,hη,lt_of_lt_of_le hN0 (le_max_left _ _),?_⟩
  intro n hn s t m hs hs1 hgap ht hm N a₀ hN L L' hL hL' B f g K p q r₀ hsub
    M hM hmass Q hQ i j hji hi ha₀ p₀ hp₀ hlen A hA hprofile
  dsimp only
  intro hpointBudget hcoverBudget V hV
  have hn3 : 3 ≤ n := by have := (le_max_right N0 6).trans hn; omega
  have ht0 : 0 ≤ t := by linarith only [hκ,hs,hgap]
  obtain ⟨hne,_,_,_,hball⟩ := blockClass_parent_endpoint_ball hN hL hL' B f g K p q r₀
    hsub hM hmass Q hQ hji hi ha₀ hp₀ ht0 hA (fun k hjk hki => (hprofile k hjk hki).1)
  have hquarter := hne.image planarQuarter
  rw [← quarterEndpointSet_eq] at hquarter
  obtain ⟨_,hchart,hsep⟩ := quarterEndpointSet_geometry Q hQ
    (classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q))
    ((Finset.filter_subset _ _).trans hL') (blockDepth_antitone N B hji) (Nat.sub_le _ _) p₀
  have hcover := blockClass_parent_quarter_midscale_cover hN hL B f g K p q r₀ hsub
    Q hQ hji hi hp₀ hn3 hlen ht0 (fun k hjk hki => (hprofile k hjk hki).2)
  rw [hlen] at hball hsep
  have he : 2*(n+1) = 2*n+2 := by omega
  have hh := hgain (n+1) (by simpa only [Nat.add_assoc] using (le_max_left N0 6).trans hn)
    s t m hs hs1 hgap ht hm _ hquarter
    (fun x hx => ⟨(hchart x hx).1.trans (by norm_num),(hchart x hx).2.trans (by norm_num)⟩)
  rw [he] at hh
  apply hh hsep
  · exact normalizedFiniteBallBound_mono_constant (by positivity) hpointBudget hball
  · exact hcover.trans (div_le_div_of_nonneg_right hcoverBudget (by positivity))
  · simpa only [Nat.add_assoc] using hV
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped BigOperators
theorem separated_pencil_configuration_logs (N : ℕ)
    (P : Finset (Space 2)) (V : Space 2 → Finset (Space 2))
    (hP : InBoundedLineChart P) (hPsep : FiniteSeparatedAt (1/(2:ℝ)^N) P)
    (hV : ∀ x ∈ P, InBoundedLineChart (V x) ∧ FiniteSeparatedAt (1/(2:ℝ)^N) (V x)) :
    Nat.log 2 (∑ x ∈ P, (V x).card)+1 ≤ 4*N+11 ∧
      Nat.log 2 (P.biUnion V).card+1 ≤ 4*N+11 := by
  have hPcard := bounded_planar_card_dyadic N P hP hPsep
  have hsum : ∑ x ∈ P, (V x).card ≤ 2^(4*N+10) := by
    calc
      _ ≤ ∑ _x ∈ P, 2^(2*N+5) := Finset.sum_le_sum fun x hx =>
        bounded_planar_card_dyadic N (V x) (hV x hx).1 (hV x hx).2
      _ = P.card*2^(2*N+5) := by simp
      _ ≤ 2^(2*N+5)*2^(2*N+5) := Nat.mul_le_mul_right _ hPcard
      _ = _ := by rw [← pow_add]; congr 1; omega
  constructor
  · simpa only [Nat.add_assoc] using packet_log_of_card_bound hsum
  · have hcard : (P.biUnion V).card ≤ 2^(4*N+10) := Finset.card_biUnion_le.trans hsum
    simpa only [Nat.add_assoc] using packet_log_of_card_bound hcard
theorem uniform_scale_cost_bounds {α β H L E F K KP R s : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hH : 0 ≤ H) (hαH : α ≤ H) (hβH : β ≤ H)
    (hL : 0 ≤ L) (hLb : L ≤ 20*β^2) (hE : E = 8*α*β) (hF : F = 2*E*R)
    (hK : 0 ≤ K) (hKP : 0 ≤ KP) (hR : 0 ≤ R) (hs : s ≤ 1) :
    L ≤ 20*H^2 ∧ E ≤ 8*H^2 ∧ F ≤ 16*R*H^2 ∧
      (2*(K*7^s)*α)*L ≤ 280*K*H^3 ∧
      2*(((K*F)*3^s)*7^s)*β ≤ 672*K*R*H^3 ∧
      (KP*F)*β ≤ 16*KP*R*H^3 ∧
      4*E*β*R ≤ 32*R*H^3 ∧
      43264*α*β^3 ≤ 43264*H^4 := by
  have h7 : (7:ℝ)^s ≤ 7 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 7) hs
  have h3 : (3:ℝ)^s ≤ 3 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) hs
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have hLH : L ≤ 20*H^2 := hLb.trans (by gcongr)
  have hEH : E ≤ 8*H^2 := by rw [hE]; nlinarith only [mul_le_mul hαH hβH hβ hH]
  have hFH : F ≤ 16*R*H^2 := by
    rw [hF]
    calc
      _ ≤ 2*(8*H^2)*R := by gcongr
      _ = _ := by ring
  refine ⟨hLH,hEH,hFH,?_,?_,?_,?_,?_⟩
  · calc
      _ ≤ (2*(K*7)*H)*(20*H^2) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ 2*(((K*(16*R*H^2))*3)*7)*H := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ (KP*(16*R*H^2))*H := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ 4*(8*H^2)*H*R := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ 43264*H*H^3 := by gcongr
      _ = _ := by ring
theorem rescaled_pencil_size_ratio {m M E β : ℝ}
    (hm : 0 < m) (hE : 0 < E) (hβ : 0 < β) (j : ℕ) :
    (M/(2:ℝ)^j)/((m/(2*E))/(2*β*(2:ℝ)^j)) = 4*E*β*(M/m) := by
  field_simp
  ring
theorem coarse_pencil_size_ratio {w β : ℝ} (hw : 0 < w) (hβ : 0 < β) :
    (2*w)/(w/(2*β)) = 4*β := by
  field_simp
  ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped BigOperators
theorem pencil_union_ratio_one_le {m : ℝ} (hm : 0 < m)
    (P : Finset (Space 2)) (V : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hV : ∀ x ∈ P, m ≤ ((V x).card:ℝ)) :
    1 ≤ ((P.biUnion V).card:ℝ)/m := by
  classical
  obtain ⟨x,hx⟩ := hP
  apply (le_div_iff₀ hm).2
  simpa only [one_mul] using (hV x hx).trans
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_biUnion_of_mem V hx)))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
theorem QuarterPencilData.mono {δ s U W m : ℝ} {P P' : Finset (Space 2)}
    {V : Space 2 → Finset (Space 2)} (h : QuarterPencilData δ s U m P V)
    (hδ : 0 ≤ δ) (hm : 0 ≤ m) (hUW : U ≤ W) (hP : P' ⊆ P) :
    QuarterPencilData δ s W m P' V := by
  intro x hx
  obtain ⟨hlo,hhi,hch,hsep,hball,hinc⟩ := h x (hP hx)
  exact ⟨hlo,hhi.trans (mul_le_mul_of_nonneg_right hUW hm),hch,hsep,
    normalizedFiniteBallBound_mono_constant hδ hUW hball,hinc⟩
theorem profileEndpointBound_trivial (N B K : ℕ) (L : Finset (CellPath 2))
    (f : CellPath 2 → List ℕ) (p : CellPath 2) (Q : DyadicCube 2)
    (i j : ℕ) (s W : ℝ) : ProfileEndpointBound N B K L f p Q i j s W 1 := by
  intro L' g q a₀ r₀ hL' C S hsub hmass ha₀ p₀ hp₀ m hm V Z hV
  apply pencil_union_ratio_one_le hm Z V
  · exact ((prefixFiber_nonempty hp₀).image _).image _
  · intro x hx
    exact (hV x hx).1
theorem ProfileEndpointBound.mono_budget {N B K i j : ℕ} {L : Finset (CellPath 2)}
    {f : CellPath 2 → List ℕ} {p : CellPath 2} {Q : DyadicCube 2} {s U W A : ℝ}
    (h : ProfileEndpointBound N B K L f p Q i j s W A) (hUW : U ≤ W) :
    ProfileEndpointBound N B K L f p Q i j s U A := by
  intro L' g q a₀ r₀ hL' C S hsub hmass ha₀ p₀ hp₀ m hm V Z hV
  exact h L' g q a₀ r₀ hL' hsub
    (hmass.trans (mul_le_mul_of_nonneg_right hUW (Nat.cast_nonneg _))) ha₀ p₀ hp₀ m hm V
    (hV.mono (by positivity) hm.le hUW Finset.Subset.rfl)
theorem ProfileEndpointBound.mono_value {N B K i j : ℕ} {L : Finset (CellPath 2)}
    {f : CellPath 2 → List ℕ} {p : CellPath 2} {Q : DyadicCube 2} {s W A D : ℝ}
    (h : ProfileEndpointBound N B K L f p Q i j s W A) (hDA : D ≤ A) :
    ProfileEndpointBound N B K L f p Q i j s W D := by
  intro L' g q a₀ r₀ hL' C S hsub hmass ha₀ p₀ hp₀ m hm V Z hV
  exact hDA.trans (h L' g q a₀ r₀ hL' hsub hmass ha₀ p₀ hp₀ m hm V hV)
theorem profileEndpointBound_retained_subset {N B K : ℕ} {L L' : Finset (CellPath 2)}
    (hL : L ⊆ cubePaths 2 N) (hL' : L' ⊆ cubePaths 2 N)
    (f g : CellPath 2 → List ℕ) (p q : CellPath 2) (Q : DyadicCube 2) (hQ : Q.side = 1)
    {i j : ℕ} (hji : j ≤ i) (hi : i ≤ K) {a₀ : ℕ} (r₀ : CellPath 2)
    (hsub : classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q) ⊆
      prefixFiber (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)) a₀ r₀)
    {W U H W' A s m : ℝ} (hW : 0 ≤ W) (hH : 0 ≤ H) (hm : 0 < m)
    (hmass : ((prefixFiber (classLeaves L (blockLabel L N B f K)
      (blockLabel L N B f K p)) a₀ r₀).card:ℝ) ≤
        W*((classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).card:ℝ))
    (ha₀ : a₀ ≤ blockDepth N B i) (p₀ : CellPath 2)
    (hp₀ : p₀ ∈ (classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).image
      (List.take (blockDepth N B i)))
    (P : Finset (Space 2)) (hP : P.Nonempty)
    (hPsub : P ⊆ quarterEndpointSet Q
      (classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q))
      (blockDepth N B i) (blockDepth N B j) p₀)
    (hsize : ((quarterEndpointSet Q
      (classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q))
      (blockDepth N B i) (blockDepth N B j) p₀).card:ℝ) ≤ H*(P.card:ℝ))
    (hbudget : (W*(2:ℝ)^(2*i))*((H*(2:ℝ)^j)*((2*B+1:ℕ):ℝ)^K) ≤ W')
    (hUW : U ≤ W') (hbound : ProfileEndpointBound N B K L f p Q i j s W' A)
    (V : Space 2 → Finset (Space 2))
    (hV : QuarterPencilData (1/(2:ℝ)^(blockDepth N B j-blockDepth N B i+2)) s U m P V) :
    A ≤ ((P.biUnion V).card:ℝ)/m := by
  obtain ⟨E,hES,hEN,hEC,u,hu,hT,hTne,hmassT,hTP⟩ :=
    blockClass_parent_refine_quarter_endpoint_subset hL hL' B f g K p q r₀
      hsub hW hmass Q hQ hji hi ha₀ p₀ hp₀ P hP hPsub hH hsize
  let T := classLeaves E (blockLabel E N B (fun _ => []) K)
    (blockLabel E N B (fun _ => []) K u)
  have hparent : p₀ ∈ T.image (List.take (blockDepth N B i)) := by
    obtain ⟨v,hv⟩ := hTne
    refine Finset.mem_image.mpr ⟨v,hv,?_⟩
    exact (Finset.mem_filter.mp (hES (hT hv))).2
  have hh := hbound E (fun _ => []) u (blockDepth N B i) p₀ hEN
    (hT.trans hEC) (hmassT.trans (mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg _)))
    le_rfl p₀ hparent m hm V (hV.mono (by positivity) hm.le hUW hTP)
  exact hh.trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left V hTP))) hm.le)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem exists_even_profile_block_budget {ε : ℝ} (hε : 0 < ε) (c : ℕ) :
    ∃ B : ℕ, 0 < B ∧ Even B ∧ ∀ m : ℕ, 0 < m →
      (((2*B+1:ℕ):ℝ)^(m+1))*(2:ℝ)^(c*(m+1)) ≤
        (2:ℝ)^(ε*((B*m:ℕ):ℝ)) := by
  obtain ⟨B0,hB0,hbudget⟩ := dyadic_quadratic_loss (half_pos hε)
    (show 0 ≤ 3*(2:ℝ)^c by positivity)
  let B := 2*B0
  have hB : 0 < B := by dsimp [B]; omega
  have hBge : B0 ≤ B := by dsimp [B]; omega
  have hbase : ((2*B+1:ℕ):ℝ)*(2:ℝ)^c ≤ (2:ℝ)^((ε/2)*(B:ℝ)) := by
    have hh := hbudget B hBge
    have hdom : ((2*B+1:ℕ):ℝ) ≤ 3*((B:ℝ)+1)^2 := by
      push_cast
      nlinarith only [sq_nonneg (B:ℝ),Nat.cast_nonneg (α := ℝ) B]
    calc
      _ ≤ (3*((B:ℝ)+1)^2)*(2:ℝ)^c := mul_le_mul_of_nonneg_right hdom (by positivity)
      _ = (3*(2:ℝ)^c)*((B:ℝ)+1)^2 := by ring
      _ ≤ Real.exp ((ε/2)*(B:ℝ)*Real.log 2) := hh
      _ = _ := by rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]; congr 1; ring
  refine ⟨B,hB,⟨B0,by dsimp [B]; omega⟩,?_⟩
  intro m hm
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hlength : (ε/2)*(B:ℝ)*(m+1:ℕ) ≤ ε*((B*m:ℕ):ℝ) := by
    push_cast
    have hh := mul_le_mul_of_nonneg_left (show (m:ℝ)+1 ≤ 2*(m:ℝ) by linarith only [hmR])
      (show 0 ≤ (ε/2)*(B:ℝ) by positivity)
    nlinarith only [hh]
  calc
    _ = (((2*B+1:ℕ):ℝ)*(2:ℝ)^c)^(m+1) := by rw [mul_pow,pow_mul]
    _ ≤ ((2:ℝ)^((ε/2)*(B:ℝ)))^(m+1) := pow_le_pow_left₀ (by positivity) hbase _
    _ = (2:ℝ)^((ε/2)*(B:ℝ)*(m+1:ℕ)) :=
      (Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlength
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem profile_retention_cost_le {W H : ℝ} (hW : 0 ≤ W) (hH : 0 ≤ H)
    {i j K : ℕ} (hi : i ≤ K) (hj : j ≤ K) (B : ℕ) :
    (W*(2:ℝ)^(2*i))*((H*(2:ℝ)^j)*((2*B+1:ℕ):ℝ)^K) ≤
      W*H*((2:ℝ)^(3*K)*((2*B+1:ℕ):ℝ)^K) := by
  calc
    _ = W*H*((2:ℝ)^(2*i+j)*((2*B+1:ℕ):ℝ)^K) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega : 2*i+j ≤ 3*K)) (by positivity))
      (mul_nonneg hW hH)
theorem profile_step_budget_bounds {H G W : ℝ} (hH : 1 ≤ H) (hG : 1 ≤ G) (hW : 1 ≤ W) :
    W ≤ profileStepBudget H G W ∧ 4*H ≤ profileStepBudget H G W ∧
      280*W*H^3 ≤ profileStepBudget H G W ∧
      672*W^2*H^3 ≤ profileStepBudget H G W ∧
      32*W*H^3 ≤ profileStepBudget H G W ∧
      W*(20*H^2)*G ≤ profileStepBudget H G W ∧
      W*(16*W*H^3)*G ≤ profileStepBudget H G W := by
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hG0 : 0 ≤ G := zero_le_one.trans hG
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have hW2 : W ≤ W^2 := by nlinarith only [hW]
  have hH2 : H^2 ≤ H^3 := by nlinarith only [sq_nonneg H,mul_le_mul_of_nonneg_left hH (sq_nonneg H)]
  have hH3 : 1 ≤ H^3 := one_le_pow₀ hH
  have hW21 : 1 ≤ W^2 := one_le_pow₀ hW
  have hHH3 : H ≤ H^3 := (show H ≤ H^2 by nlinarith only [hH]).trans hH2
  have hcore : W^2*H^3 ≤ profileStepBudget H G W := by
    dsimp [profileStepBudget]
    calc
      _ ≤ 1024*(W^2*H^3) := by nlinarith only [mul_nonneg (sq_nonneg W) (pow_nonneg hH0 3)]
      _ ≤ _ := by
        convert le_mul_of_one_le_right (show 0 ≤ 1024*(W^2*H^3) by positivity) hG using 1 <;> (first | rfl | ring)
  have bound {c : ℝ} (_hc : 0 ≤ c) (hc' : c ≤ 1024) :
      c*W^2*H^3*G ≤ profileStepBudget H G W := by
    dsimp [profileStepBudget]
    gcongr
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact (hW2.trans (le_mul_of_one_le_right (sq_nonneg W) hH3)).trans hcore
  · calc
      4*H ≤ 4*W^2*H^3*G := by
        calc
          _ ≤ 4*W^2*H^3 := by
            calc
              _ ≤ 4*H^3 := mul_le_mul_of_nonneg_left hHH3 (by norm_num)
              _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hW21 (pow_nonneg hH0 3)]
          _ ≤ _ := le_mul_of_one_le_right (by positivity) hG
      _ ≤ _ := bound (by norm_num) (by norm_num)
  · calc
      _ ≤ 280*W^2*H^3 := by gcongr
      _ ≤ 280*W^2*H^3*G := le_mul_of_one_le_right (by positivity) hG
      _ ≤ _ := bound (by norm_num) (by norm_num)
  · exact (le_mul_of_one_le_right (by positivity) hG).trans
      (bound (c := 672) (by norm_num) (by norm_num))
  · calc
      _ ≤ 32*W^2*H^3 := by gcongr
      _ ≤ 32*W^2*H^3*G := le_mul_of_one_le_right (by positivity) hG
      _ ≤ _ := bound (by norm_num) (by norm_num)
  · calc
      _ = 20*W*H^2*G := by ring
      _ ≤ 20*W^2*H^3*G := by gcongr
      _ ≤ _ := bound (by norm_num) (by norm_num)
  · calc
      _ = 16*W^2*H^3*G := by ring
      _ ≤ _ := bound (by norm_num) (by norm_num)
theorem profile_label_cost_one_le (B K : ℕ) :
    1 ≤ (2:ℝ)^(3*K)*((2*B+1:ℕ):ℝ)^K := by
  apply one_le_mul_of_one_le_of_one_le
  · exact one_le_pow₀ (by norm_num)
  · apply one_le_pow₀
    exact_mod_cast (show 1 ≤ 2*B+1 by omega)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped BigOperators
theorem quarter_endpoint_budgeted_scale_product {N a b c : ℕ}
    (hac : a ≤ c) (hcb : c ≤ b) (Q : DyadicCube 2) (hQ : Q.side = 1)
    (C : Finset (CellPath 2)) (hC : C ⊆ cubePaths 2 N) (hbN : b ≤ N)
    (p₀ : CellPath 2) (hp₀ : p₀ ∈ C.image (List.take a))
    {s W m : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hW : 1 ≤ W) (hm : 0 < m)
    (V : Space 2 → Finset (Space 2))
    (hV : QuarterPencilData (1/(2:ℝ)^(b-a+2)) s W m (quarterEndpointSet Q C a b p₀) V) :
    let H : ℝ := (4*(N+2)+11:ℕ)
    let U0 := profileStepBudget H 1 W
    let P := quarterEndpointSet Q C a b p₀
    let D := quarterEndpointSet Q C a c p₀
    ∃ R ⊆ D, R.Nonempty ∧ (D.card:ℝ) ≤ (20*H^2)*(R.card:ℝ) ∧
      ∃ m₀ : ℝ, 0 < m₀ ∧ ∃ U : Space 2 → Finset (Space 2),
        QuarterPencilData (1/(2:ℝ)^(c-a+2)) s U0 m₀ R U ∧
        ∀ r ∈ prefixChildren C a c p₀, quarterEndpointPoint Q a p₀ r ∈ R →
          ∃ P' ⊆ quarterEndpointSet Q C c b r, P'.Nonempty ∧
            ((quarterEndpointSet Q C c b r).card:ℝ) ≤ (16*W*H^3)*(P'.card:ℝ) ∧
            ∃ m₁ : ℝ, 0 < m₁ ∧ ∃ T : Space 2 → Finset (Space 2),
              QuarterPencilData (1/(2:ℝ)^(b-c+2)) s U0 m₁ P' T ∧
              (((R.biUnion U).card:ℝ)/m₀)*(((P'.biUnion T).card:ℝ)/m₁) ≤
                (43264*H^4)*(((P.biUnion V).card:ℝ)/m) := by
  let H : ℝ := (4*(N+2)+11:ℕ)
  let P := quarterEndpointSet Q C a b p₀
  let Jv := Nat.log 2 (∑ x ∈ P, (V x).card)+1
  let Jg := Nat.log 2 (P.biUnion V).card+1
  have hH : 1 ≤ H := by dsimp [H]; exact_mod_cast (show 1 ≤ 4*(N+2)+11 by omega)
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have hδ : 0 ≤ 1/(2:ℝ)^(b-a+2) := by positivity
  obtain ⟨_,hchart,hsep⟩ := quarterEndpointSet_geometry Q hQ C hC (hac.trans hcb) hbN p₀
  have hmesh : 1/(2:ℝ)^(N+2) ≤ 1/(2:ℝ)^(b-a+2) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hlogs := separated_pencil_configuration_logs (N+2) P V
    (fun x hx => ⟨(hchart x hx).1.trans (by norm_num),(hchart x hx).2.trans (by norm_num)⟩)
    (fun x hx y hy hxy => hmesh.trans (hsep x hx y hy hxy))
    (fun x hx => ⟨(hV x hx).2.2.1,
      fun u hu v hv huv => hmesh.trans ((hV x hx).2.2.2.1 u hu v hv huv)⟩)
  have hJvH : (Jv:ℝ) ≤ H := by dsimp [Jv,H]; exact_mod_cast hlogs.1
  have hJgH : (Jg:ℝ) ≤ H := by dsimp [Jg,H]; exact_mod_cast hlogs.2
  have hJv : 0 < (Jv:ℝ) := by dsimp [Jv]; positivity
  have hJg : 0 < (Jg:ℝ) := by dsimp [Jg]; positivity
  have hball : ∀ r ∈ prefixChildren C a c p₀,
      NormalizedFiniteBallBound (1/(2:ℝ)^(b-c+2)) 0 1 (quarterEndpointSet Q C c b r) := by
    intro r hr z ρ hρ hρ1
    simp only [Real.rpow_zero,mul_one,one_mul]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
  obtain ⟨L,E,F,w,hL,hLb,hE,hF,hw,R,hRD,hR,hRcount,U,hU,hcells⟩ :=
    quarter_endpoint_scale_product hac hcb Q hQ C hC hbN p₀ hp₀ hs hW
      (by norm_num) hm (mul_pos (zero_lt_one.trans_le hW) hm) hball V
      (fun x hx => ⟨(hV x hx).1,(hV x hx).2.1,(hV x hx).2.2.2.2.1,(hV x hx).2.2.2.2.2⟩)
  have hE0 : 0 < E := by rw [hE]; positivity
  have hFE : F = 2*E*W := by rw [hF]; field_simp
  obtain ⟨hLH,_,_,hcoarse,hfine,hpoint,hratio,hprod⟩ :=
    uniform_scale_cost_bounds hJv.le hJg.le (zero_le_one.trans hH) hJvH hJgH hL.le hLb hE hFE
      hW0 (by norm_num : (0:ℝ) ≤ 1) hW0 hs1
  obtain ⟨_,hsizeC,hballC,hballF,hsizeF,_,_⟩ := profile_step_budget_bounds (G := 1) hH (by norm_num) hW
  have hpoint' : F*(Jg:ℝ) ≤ 16*W*H^3 := by simpa only [one_mul,mul_one] using hpoint
  have hfine' : 2*(((W*F)*3^s)*7^s)*(Jg:ℝ) ≤ 672*W^2*H^3 := by
    convert hfine using 1 <;> (first | rfl | ring)
  let m₀ := w/(2*(Jg:ℝ))
  have hm₀ : 0 < m₀ := by dsimp [m₀]; positivity
  have hratioC : 2*w ≤ profileStepBudget H 1 W*m₀ := by
    apply (div_le_iff₀ hm₀).mp
    rw [coarse_pencil_size_ratio hw hJg]
    exact (mul_le_mul_of_nonneg_left hJgH (by norm_num)).trans hsizeC
  refine ⟨R,hRD,hR,hRcount.trans (mul_le_mul_of_nonneg_right hLH (Nat.cast_nonneg _)),
    m₀,hm₀,U,?_,?_⟩
  · intro z hz
    obtain ⟨hlo,hhi,hch,hsp,hb,hinc⟩ := hU z hz
    exact ⟨hlo,hhi.trans hratioC,hch,hsp,
      normalizedFiniteBallBound_mono_constant (by positivity) (hcoarse.trans hballC) hb,hinc⟩
  · intro r hr hrR
    obtain ⟨j,P',hPsub,hP,hPcount,_,_,_,T,hT,hproduct⟩ := hcells r hr hrR
    let m₁ := (m/(2*E))/(2*(Jg:ℝ)*(2:ℝ)^j)
    have hm₁ : 0 < m₁ := by dsimp [m₁]; positivity
    have hratioF : (W*m)/(2:ℝ)^j ≤ profileStepBudget H 1 W*m₁ := by
      apply (div_le_iff₀ hm₁).mp
      rw [rescaled_pencil_size_ratio hm hE0 hJg]
      have he : (W*m)/m = W := by field_simp
      rw [he]
      exact hratio.trans hsizeF
    refine ⟨P',hPsub,hP,hPcount.trans
      (mul_le_mul_of_nonneg_right hpoint' (Nat.cast_nonneg _)),m₁,hm₁,T,?_,?_⟩
    · intro x hx
      obtain ⟨_,hch,hsp,hb,hinc,hlo,hhi⟩ := hT x hx
      exact ⟨hlo,hhi.trans hratioF,hch,hsp,
        normalizedFiniteBallBound_mono_constant (by positivity) (hfine'.trans hballF) hb,hinc⟩
    · exact hproduct.trans (mul_le_mul_of_nonneg_right hprod (by positivity))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
theorem profileEndpointBound_split {N B K : ℕ} {L : Finset (CellPath 2)}
    (hL : L ⊆ cubePaths 2 N) (f : CellPath 2 → List ℕ) (p : CellPath 2)
    (Q : DyadicCube 2) (hQ : Q.side = 1)
    {i j k : ℕ} (hjk : j ≤ k) (hki : k ≤ i) (hi : i ≤ K)
    {s W A D : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hW : 1 ≤ W) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hleft : ProfileEndpointBound N B K L f p Q i k s
      (profileStepBudget (4*(N+2)+11:ℕ) ((2:ℝ)^(3*K)*((2*B+1:ℕ):ℝ)^K) W) A)
    (hright : ProfileEndpointBound N B K L f p Q k j s
      (profileStepBudget (4*(N+2)+11:ℕ) ((2:ℝ)^(3*K)*((2*B+1:ℕ):ℝ)^K) W) D) :
    ProfileEndpointBound N B K L f p Q i j s W (A*D/(43264*((4*(N+2)+11:ℕ):ℝ)^4)) := by
  let H : ℝ := (4*(N+2)+11:ℕ)
  let G := (2:ℝ)^(3*K)*((2*B+1:ℕ):ℝ)^K
  let W' := profileStepBudget H G W
  have hH : 1 ≤ H := by dsimp [H]; exact_mod_cast (show 1 ≤ 4*(N+2)+11 by omega)
  have hG : 1 ≤ G := profile_label_cost_one_le B K
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have hU : profileStepBudget H 1 W ≤ W' := by
    dsimp [W',profileStepBudget]
    gcongr
  obtain ⟨_,_,_,_,_,hcoarseCost,hfineCost⟩ := profile_step_budget_bounds hH hG hW
  intro L' g q a₀ r₀ hL' C S hsub hmass ha₀ p₀ hp₀ m hm V Z hV
  have hSN : S ⊆ cubePaths 2 N := (Finset.filter_subset _ _).trans hL'
  obtain ⟨R,hRD,hR,hRcount,m₀,hm₀,U,hUdata,hcells⟩ :=
    quarter_endpoint_budgeted_scale_product (blockDepth_antitone N B hki)
      (blockDepth_antitone N B hjk) Q hQ S hSN (Nat.sub_le _ _) p₀ hp₀ hs hs1 hW hm V hV
  have hcoarseBudget : (W*(2:ℝ)^(2*i))*
      (((20*H^2)*(2:ℝ)^k)*((2*B+1:ℕ):ℝ)^K) ≤ W' := by
    exact (profile_retention_cost_le hW0 (by positivity) hi (hki.trans hi) B).trans hcoarseCost
  have hleftValue : A ≤ ((R.biUnion U).card:ℝ)/m₀ :=
    profileEndpointBound_retained_subset hL hL' f g p q Q hQ hki hi r₀ hsub
      hW0 (by positivity) hm₀ hmass ha₀ p₀ hp₀ R hR hRD hRcount hcoarseBudget hU hleft U hUdata
  obtain ⟨z,hz⟩ := hR
  obtain ⟨r,hr,he⟩ := Finset.mem_image.mp (hRD hz)
  have hrR : quarterEndpointPoint Q (blockDepth N B i) p₀ r ∈ R := by rw [he]; exact hz
  obtain ⟨P',hPsub,hP,hPcount,m₁,hm₁,T,hT,hproduct⟩ := hcells r hr hrR
  have hfineBudget : (W*(2:ℝ)^(2*k))*
      (((16*W*H^3)*(2:ℝ)^j)*((2*B+1:ℕ):ℝ)^K) ≤ W' := by
    exact (profile_retention_cost_le hW0 (by positivity) (hki.trans hi)
      (hjk.trans (hki.trans hi)) B).trans hfineCost
  have hrightValue : D ≤ ((P'.biUnion T).card:ℝ)/m₁ :=
    profileEndpointBound_retained_subset hL hL' f g p q Q hQ hjk (hki.trans hi) r₀ hsub
      hW0 (by positivity) hm₁ hmass (ha₀.trans (blockDepth_antitone N B hki)) r
      (prefixChildren_mem_image hr) P' hP hPsub hPcount hfineBudget hU hright T hT
  apply (div_le_iff₀ (show 0 < 43264*H^4 by positivity)).2
  calc
    A*D ≤ (((R.biUnion U).card:ℝ)/m₀)*(((P'.biUnion T).card:ℝ)/m₁) :=
      mul_le_mul hleftValue hrightValue hD (hA.trans hleftValue)
    _ ≤ (43264*H^4)*(((Z.biUnion V).card:ℝ)/m) := hproduct
    _ = _ := mul_comm _ _
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped BigOperators
theorem profileBudgetSequence_one_le {H G W : ℝ}
    (hH : 1 ≤ H) (hG : 1 ≤ G) (hW : 1 ≤ W) (n : ℕ) :
    1 ≤ profileBudgetSequence H G W n := by
  induction n with
  | zero => exact hW
  | succ n ih => exact ih.trans (profile_step_budget_bounds hH hG ih).1
theorem profileBudgetSequence_monotone {H G W : ℝ}
    (hH : 1 ≤ H) (hG : 1 ≤ G) (hW : 1 ≤ W) :
    Monotone (profileBudgetSequence H G W) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (profile_step_budget_bounds hH hG (profileBudgetSequence_one_le hH hG hW n)).1
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem dyadic_polynomial_loss {η C : ℝ} (hη : 0 < η) (hC : 0 ≤ C) (p : ℕ) :
    ∃ N0 : ℕ, 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      C*((N:ℝ)+1)^p ≤ Real.exp (η*(N:ℝ)*Real.log 2) := by
  let a := η*Real.log 2
  have ha : 0 < a := mul_pos hη (Real.log_pos (by norm_num))
  have hfac : 0 < ((p+1).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  obtain ⟨N0,hN0⟩ := exists_nat_gt (max 1
    (C*2^p*((p+1).factorial:ℝ)/a^(p+1)))
  have hN01 : (1:ℝ) ≤ N0 := (le_max_left _ _).trans hN0.le
  refine ⟨N0,by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN01),?_⟩
  intro N hN
  have hNN : (N0:ℝ) ≤ N := Nat.cast_le.mpr hN
  have hN1 : (1:ℝ) ≤ N := hN01.trans hNN
  have hscale : C*2^p*((p+1).factorial:ℝ) ≤ a^(p+1)*(N:ℝ) := by
    have hh := (le_max_right _ _).trans (hN0.le.trans hNN)
    exact (div_le_iff₀ (pow_pos ha _)).mp hh |>.trans_eq (mul_comm _ _)
  have hmult := mul_le_mul_of_nonneg_right hscale (pow_nonneg (Nat.cast_nonneg N) p)
  have hpoly : C*(2*(N:ℝ))^p ≤ (a*(N:ℝ))^(p+1)/((p+1).factorial:ℝ) := by
    apply (le_div_iff₀ hfac).2
    convert hmult using 1 <;> simp only [mul_pow,pow_succ] <;> ring
  calc
    _ ≤ C*(2*(N:ℝ))^p := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith only [hN1]) p) hC
    _ ≤ (a*(N:ℝ))^(p+1)/((p+1).factorial:ℝ) := hpoly
    _ ≤ Real.exp (a*(N:ℝ)) := Real.pow_div_factorial_le_exp (a*(N:ℝ)) (by positivity) (p+1)
    _ = _ := by congr 1; dsimp [a]; ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem profileBudgetSequence_eq (H G W : ℝ) (n : ℕ) :
    profileBudgetSequence H G W n =
      (1024*H^3*G)^(2^n-1)*W^(2^n) := by
  induction n with
  | zero => simp [profileBudgetSequence]
  | succ n ih =>
    rw [profileBudgetSequence,ih]
    let C := 1024*H^3*G
    have hp : 1 ≤ 2^n := Nat.one_le_pow n 2 (by omega)
    calc
      _ = C*((C^(2^n-1))^2*(W^(2^n))^2) := by dsimp [profileStepBudget,C]; ring
      _ = C^(1+(2^n-1)*2)*W^((2^n)*2) := by
        rw [← pow_mul,← pow_mul,pow_add,pow_one]
        ring
      _ = _ := by
        have he : 1+(2^n-1)*2 = 2^(n+1)-1 := by rw [pow_succ]; omega
        rw [he,pow_succ]
theorem profileBudgetSequence_power_bound {H G W lam ξ : ℝ} {N : ℕ}
    (hH : 0 ≤ H) (hG : 0 ≤ G) (hW : 0 ≤ W)
    (hC : 1024*H^3*G ≤ (2:ℝ)^(ξ*(N:ℝ)))
    (hWb : W ≤ (2:ℝ)^(lam*(N:ℝ))) (n : ℕ) :
    profileBudgetSequence H G W n ≤
      (2:ℝ)^((((2^n-1:ℕ):ℝ)*ξ+((2^n:ℕ):ℝ)*lam)*(N:ℝ)) := by
  rw [profileBudgetSequence_eq]
  calc
    _ ≤ ((2:ℝ)^(ξ*(N:ℝ)))^(2^n-1)*((2:ℝ)^(lam*(N:ℝ)))^(2^n) := by
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hC _)
        (pow_le_pow_left₀ hW hWb _) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem exists_uniform_profile_iteration_budget {ε : ℝ} (hε : 0 < ε) (J : ℕ) :
    ∃ B : ℕ, 0 < B ∧ Even B ∧ ∃ lam : ℝ, 0 < lam ∧ ∃ N0 : ℕ, 0 < N0 ∧
      ∀ m : ℕ, 0 < m → N0 ≤ B*m → ∀ j : ℕ, j ≤ J →
        let N := B*m
        let H : ℝ := (4*(N+2)+11:ℕ)
        let G := (2:ℝ)^(3*(m+1))*((2*B+1:ℕ):ℝ)^(m+1)
        profileBudgetSequence H G ((2:ℝ)^(lam*(N:ℝ))) j ≤ (2:ℝ)^(ε*(N:ℝ)) ∧
        G ≤ (2:ℝ)^((lam/4)*(N:ℝ)) := by
  let p : ℝ := ((2^J:ℕ):ℝ)
  have hp : 0 < p := by dsimp [p]; positivity
  let lam := ε/(4*p)
  have hlam : 0 < lam := by dsimp [lam]; positivity
  obtain ⟨B,hB,hBeven,hblock⟩ := exists_even_profile_block_budget (show 0 < lam/4 by positivity) 3
  obtain ⟨N0,hN0,hpoly⟩ := dyadic_polynomial_loss hlam
    (show 0 ≤ (1024:ℝ)*19^3 by positivity) 3
  refine ⟨B,hB,hBeven,lam,hlam,N0,hN0,?_⟩
  intro m hm hN j hj
  let N := B*m
  let H : ℝ := (4*(N+2)+11:ℕ)
  let G := (2:ℝ)^(3*(m+1))*((2*B+1:ℕ):ℝ)^(m+1)
  have hN0' : N0 ≤ N := hN
  have hH0 : 0 ≤ H := by dsimp [H]; positivity
  have hH : 1 ≤ H := by dsimp [H]; exact_mod_cast (show 1 ≤ 4*(N+2)+11 by omega)
  have hG : 1 ≤ G := profile_label_cost_one_le B (m+1)
  have hGsmall : G ≤ (2:ℝ)^((lam/4)*(N:ℝ)) := by
    simpa only [G,N,mul_comm] using hblock m hm
  have hGbound : G ≤ (2:ℝ)^(lam*(N:ℝ)) := hGsmall.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by linarith only [hlam] : lam/4 ≤ lam) (Nat.cast_nonneg N)))
  have hHbound : H ≤ 19*((N:ℝ)+1) := by
    dsimp [H]
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) N]
  have hpolybound : 1024*H^3 ≤ (2:ℝ)^(lam*(N:ℝ)) := by
    calc
      _ ≤ (1024:ℝ)*(19*((N:ℝ)+1))^3 := by gcongr
      _ = (1024:ℝ)*19^3*((N:ℝ)+1)^3 := by ring
      _ ≤ Real.exp (lam*(N:ℝ)*Real.log 2) := hpoly N hN0'
      _ = _ := by rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]; congr 1; ring
  have hC : 1024*H^3*G ≤ (2:ℝ)^((2*lam)*(N:ℝ)) := by
    calc
      _ ≤ (2:ℝ)^(lam*(N:ℝ))*(2:ℝ)^(lam*(N:ℝ)) :=
        mul_le_mul hpolybound hGbound (zero_le_one.trans hG) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; congr 1; ring
  have hW : 1 ≤ (2:ℝ)^(lam*(N:ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
  have hlast := profileBudgetSequence_power_bound hH0 (zero_le_one.trans hG)
    (show 0 ≤ (2:ℝ)^(lam*(N:ℝ)) by positivity) hC le_rfl J
  have hpow : (((2^J-1:ℕ):ℝ)*(2*lam)+((2^J:ℕ):ℝ)*lam) ≤ ε := by
    have hsub : ((2^J-1:ℕ):ℝ) ≤ p := by dsimp [p]; exact_mod_cast Nat.sub_le (2^J) 1
    have he : p*lam = ε/4 := by dsimp [lam]; field_simp
    have hh := mul_le_mul_of_nonneg_right hsub (show 0 ≤ 2*lam by positivity)
    nlinarith only [hh,he,hε]
  refine ⟨?_,hGsmall⟩
  calc
    _ ≤ profileBudgetSequence H G ((2:ℝ)^(lam*(N:ℝ))) J :=
      profileBudgetSequence_monotone hH hG hW hj
    _ ≤ (2:ℝ)^((((2^J-1:ℕ):ℝ)*(2*lam)+((2^J:ℕ):ℝ)*lam)*(N:ℝ)) := hlast
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg N))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped BigOperators
theorem OrderedBlockIntervals.end_le {i j : ℕ} {R : List (ℕ × ℕ)}
    (h : OrderedBlockIntervals i j R) : j ≤ i := by
  induction R generalizing i with
  | nil => exact h
  | cons c R ih => exact (ih h.2.2).trans (h.2.1.trans h.1)
theorem profileEndpointBound_ordered_intervals {N B K : ℕ} {L : Finset (CellPath 2)}
    (hL : L ⊆ cubePaths 2 N) (f : CellPath 2 → List ℕ) (p : CellPath 2)
    (Q : DyadicCube 2) (hQ : Q.side = 1) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (R : List (ℕ × ℕ)) (i j : ℕ) (hR : OrderedBlockIntervals i j R) (hi : i ≤ K)
    (F : ℕ × ℕ → ℝ) (hF : ∀ c ∈ R, 0 ≤ F c)
    (W : ℕ → ℝ) (hW : ∀ k, 1 ≤ W k) (hWmono : Monotone W)
    (hWstep : ∀ k, W (k+1) = profileStepBudget (4*(N+2)+11:ℕ)
      ((2:ℝ)^(3*K)*((2*B+1:ℕ):ℝ)^K) (W k))
    (hbase : ∀ c ∈ R, ProfileEndpointBound N B K L f p Q c.1 c.2 s (W (2*R.length)) (F c)) :
    ProfileEndpointBound N B K L f p Q i j s (W 0)
      ((R.map F).prod/(43264*((4*(N+2)+11:ℕ):ℝ)^4)^(2*R.length)) := by
  induction R generalizing i W with
  | nil => simpa using profileEndpointBound_trivial N B K L f p Q i j s (W 0)
  | cons c R ih =>
    obtain ⟨hci,hcc,hrest⟩ := hR
    have hcK : c.1 ≤ K := hci.trans hi
    have hdK : c.2 ≤ K := hcc.trans hcK
    have hhead := (hbase c (by simp)).mono_budget
      (hWmono (show 2 ≤ 2*(c::R).length by simp))
    have htail := ih c.2 hrest hdK (fun c hc => hF c (by simp [hc]))
      (fun k => W (k+2)) (fun k => hW (k+2))
      (fun a b hab => hWmono (Nat.add_le_add_right hab 2))
      (fun k => by simpa only [Nat.add_assoc] using hWstep (k+2)) (by
        intro d hd
        have hh := hbase d (by simp [hd])
        exact hh)
    have htail0 : 0 ≤ (R.map F).prod/(43264*((4*(N+2)+11:ℕ):ℝ)^4)^(2*R.length) := by
      apply div_nonneg
      · apply List.prod_nonneg
        intro x hx
        obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
        exact hF d (by simp [hd])
      · positivity
    have hFc : 0 ≤ F c := hF c (by simp)
    rw [hWstep 1] at hhead htail
    have hmid := profileEndpointBound_split hL f p Q hQ hrest.end_le hcc hcK
      hs hs1 (hW 1) hFc htail0 hhead htail
    have hmid0 : 0 ≤ F c*((R.map F).prod/(43264*((4*(N+2)+11:ℕ):ℝ)^4)^(2*R.length))/
        (43264*((4*(N+2)+11:ℕ):ℝ)^4) := by positivity
    have hgap := profileEndpointBound_trivial N B K L f p Q i c.1 s (W 1)
    rw [hWstep 0] at hgap hmid
    have hh := profileEndpointBound_split hL f p Q hQ (hrest.end_le.trans hcc) hci hi
      hs hs1 (hW 0) (by norm_num : (0:ℝ) ≤ 1) hmid0 hgap hmid
    have he : 1*(F c*((R.map F).prod/(43264*((4*(N+2)+11:ℕ):ℝ)^4)^(2*R.length))/
        (43264*((4*(N+2)+11:ℕ):ℝ)^4))/(43264*((4*(N+2)+11:ℕ):ℝ)^4) =
        (((c::R).map F).prod)/(43264*((4*(N+2)+11:ℕ):ℝ)^4)^(2*(c::R).length) := by
      rw [List.map_cons,List.prod_cons,List.length_cons,
        show 2*(R.length+1) = 2*R.length+2 by omega,pow_add]
      ring
    simpa only [he] using hh
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
theorem intervalSecantError_change_interval (f : ℝ → ℝ) (a h u x : ℝ)
    {k : ℝ} (hk : k ≠ 0) :
    intervalSecantError f u k x-intervalSecantError f a h x =
      -((1-(x-u)/k)*intervalSecantError f a h u+
        ((x-u)/k)*intervalSecantError f a h (u+k)) := by
  unfold intervalSecantError intervalSecantSlope
  field_simp [hk]
  ring
theorem intervalSecantError_change_bound (f : ℝ → ℝ) (a h u : ℝ)
    {k A : ℝ} (hk : 0 < k)
    (hleft : |intervalSecantError f a h u| ≤ A)
    (hright : |intervalSecantError f a h (u+k)| ≤ A)
    {x : ℝ} (hx : x ∈ Icc u (u+k)) :
    |intervalSecantError f u k x-intervalSecantError f a h x| ≤ A := by
  have ht0 : 0 ≤ (x-u)/k := div_nonneg (sub_nonneg.mpr hx.1) hk.le
  have ht1 : (x-u)/k ≤ 1 := (div_le_iff₀ hk).2 (by linarith [hx.2])
  have hs0 : 0 ≤ 1-(x-u)/k := sub_nonneg.mpr ht1
  rw [intervalSecantError_change_interval f a h u x hk.ne',abs_neg]
  calc
    _ ≤ |(1-(x-u)/k)*intervalSecantError f a h u|+
        |((x-u)/k)*intervalSecantError f a h (u+k)| := abs_add_le _ _
    _ = (1-(x-u)/k)*|intervalSecantError f a h u|+
        ((x-u)/k)*|intervalSecantError f a h (u+k)| := by
      rw [abs_mul,abs_mul,abs_of_nonneg hs0,abs_of_nonneg ht0]
    _ ≤ (1-(x-u)/k)*A+((x-u)/k)*A := add_le_add
      (mul_le_mul_of_nonneg_left hleft hs0) (mul_le_mul_of_nonneg_left hright ht0)
    _ = A := by ring
theorem intervalSecantError_at_end (f : ℝ → ℝ) (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    intervalSecantError f a h (a+h) = 0 := by
  unfold intervalSecantError intervalSecantSlope
  field_simp [hh]
  ring
theorem intervalSecantError_near_endpoints {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    (a : ℝ) {h u k ρ : ℝ} (hh : 0 < h)
    (hu : |u-a| ≤ ρ) (hv : |u+k-(a+h)| ≤ ρ) :
    |intervalSecantError f a h u| ≤ 4*ρ ∧
      |intervalSecantError f a h (u+k)| ≤ 4*ρ := by
  have hleft := intervalSecantError_abs_sub_le hf a hh u a
  have hright := intervalSecantError_abs_sub_le hf a hh (u+k) (a+h)
  have ha : intervalSecantError f a h a = 0 := by simp [intervalSecantError]
  rw [ha,sub_zero] at hleft
  rw [intervalSecantError_at_end f a hh.ne',sub_zero] at hright
  constructor
  · exact hleft.trans (mul_le_mul_of_nonneg_left hu (by norm_num))
  · exact hright.trans (mul_le_mul_of_nonneg_left hv (by norm_num))
theorem intervalSecantError_grid_stability {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    (a : ℝ) {h u k ρ : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hu : |u-a| ≤ ρ) (hv : |u+k-(a+h)| ≤ ρ)
    {x : ℝ} (hx : x ∈ Icc u (u+k)) :
    |intervalSecantError f u k x-intervalSecantError f a h x| ≤ 4*ρ := by
  have he := intervalSecantError_near_endpoints hf a hh hu hv
  exact intervalSecantError_change_bound f a h u hk he.1 he.2 hx
theorem intervalSecantSlope_change_interval (f : ℝ → ℝ) (a h u : ℝ)
    {k : ℝ} (hk : k ≠ 0) :
    intervalSecantSlope f u k-intervalSecantSlope f a h =
      (intervalSecantError f a h (u+k)-intervalSecantError f a h u)/k := by
  unfold intervalSecantError intervalSecantSlope
  field_simp [hk]
  ring
theorem intervalSecantSlope_change_bound (f : ℝ → ℝ) (a h u : ℝ)
    {k A : ℝ} (hk : 0 < k)
    (hleft : |intervalSecantError f a h u| ≤ A)
    (hright : |intervalSecantError f a h (u+k)| ≤ A) :
    |intervalSecantSlope f u k-intervalSecantSlope f a h| ≤ 2*A/k := by
  rw [intervalSecantSlope_change_interval f a h u hk.ne',abs_div,abs_of_pos hk]
  apply div_le_div_of_nonneg_right _ hk.le
  have he : |intervalSecantError f a h (u+k)-intervalSecantError f a h u| ≤
      |intervalSecantError f a h (u+k)|+|intervalSecantError f a h u| := by
    simpa only [sub_eq_add_neg,abs_neg] using
      abs_add_le (intervalSecantError f a h (u+k)) (-intervalSecantError f a h u)
  linarith
theorem intervalSecantSlope_grid_stability {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    (a : ℝ) {h u k ρ : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hu : |u-a| ≤ ρ) (hv : |u+k-(a+h)| ≤ ρ) :
    |intervalSecantSlope f u k-intervalSecantSlope f a h| ≤ 8*ρ/k := by
  have he := intervalSecantError_near_endpoints hf a hh hu hv
  convert intervalSecantSlope_change_bound f a h u hk he.1 he.2 using 1 <;> (first | rfl | ring)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem profileGridLeft_bounds {n : ℕ} (hn : 0 < n) (a : ℝ) :
    a ≤ profileGridLeft n a ∧ profileGridLeft n a ≤ a+1/(n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · apply (le_div_iff₀ hnR).2
    simpa only [mul_comm] using Int.le_ceil ((n : ℝ)*a)
  · apply (div_le_iff₀ hnR).2
    have hb := (Int.ceil_lt_add_one ((n : ℝ)*a)).le
    have he : (a+1/(n : ℝ))*(n : ℝ) = (n : ℝ)*a+1 := by field_simp
    rw [he]
    exact hb
theorem profileGridRight_bounds {n : ℕ} (hn : 0 < n) (b : ℝ) :
    b-1/(n : ℝ) ≤ profileGridRight n b ∧ profileGridRight n b ≤ b := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · apply (le_div_iff₀ hnR).2
    have hb := (Int.lt_floor_add_one ((n : ℝ)*b)).le
    have he : (b-1/(n : ℝ))*(n : ℝ) = (n : ℝ)*b-1 := by field_simp
    rw [he]
    linarith
  · apply (div_le_iff₀ hnR).2
    simpa only [mul_comm] using Int.floor_le ((n : ℝ)*b)
theorem profileGrid_interval_bounds {n : ℕ} (hn : 0 < n) (a h : ℝ) :
    profileGridRight n (a+h)-profileGridLeft n a ≤ h ∧
    h-2/(n : ℝ) ≤ profileGridRight n (a+h)-profileGridLeft n a ∧
    |profileGridLeft n a-a| ≤ 1/(n : ℝ) ∧
    |profileGridRight n (a+h)-(a+h)| ≤ 1/(n : ℝ) := by
  have hl := profileGridLeft_bounds hn a
  have hr := profileGridRight_bounds hn (a+h)
  have he : 2/(n : ℝ) = 2*(1/(n : ℝ)) := by ring
  refine ⟨by linarith,by rw [he]; linarith,?_,?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hl.1)]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hr.2)]
    linarith
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
 theorem ordered_interval_length_le {S : List (ℝ × ℝ)} {a b : ℝ} (hab : a ≤ b)
    (hord : S.Pairwise (fun c d => c.1+c.2 ≤ d.1))
    (hb : ∀ c ∈ S, a ≤ c.1 ∧ c.1+c.2 ≤ b ∧ 0 ≤ c.2) :
    (S.map Prod.snd).sum ≤ b-a := by
  induction S generalizing a with
  | nil => simpa using sub_nonneg.mpr hab
  | cons c S ih =>
    rw [List.pairwise_cons] at hord
    have hc := hb c (by simp)
    have hs := ih (a := c.1+c.2) hc.2.1 hord.2 (by
      intro d hd
      exact ⟨hord.1 d hd,(hb d (by simp [hd])).2⟩)
    simp only [List.map_cons,List.sum_cons]
    linarith
 theorem ordered_interval_count_bound {S : List (ℝ × ℝ)} {a b τ : ℝ} (hab : a ≤ b)
    (hord : S.Pairwise (fun c d => c.1+c.2 ≤ d.1))
    (hb : ∀ c ∈ S, a ≤ c.1 ∧ c.1+c.2 ≤ b ∧ 0 ≤ c.2)
    (hτ : ∀ c ∈ S, τ ≤ c.2) :
    τ*(S.length : ℝ) ≤ b-a := by
  have hsum : τ*(S.length : ℝ) ≤ (S.map Prod.snd).sum := by
    induction S with
    | nil => simp
    | cons c S ih =>
      have ht : ∀ d ∈ S, τ ≤ d.2 := fun d hd => hτ d (by simp [hd])
      have hi := ih (by simpa using hord.of_cons) (fun d hd => hb d (by simp [hd])) ht
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons]
      linarith [hτ c (by simp)]
  exact hsum.trans (ordered_interval_length_le hab hord hb)
 theorem ordered_profile_increment_lower {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {S : List (ℝ × ℝ)} {a b : ℝ} (hab : a ≤ b)
    (hord : S.Pairwise (fun c d => c.1+c.2 ≤ d.1))
    (hb : ∀ c ∈ S, a ≤ c.1 ∧ c.1+c.2 ≤ b ∧ 0 ≤ c.2) :
    f b-f a-2*((b-a)-(S.map Prod.snd).sum) ≤
      (S.map (fun c => f (c.1+c.2)-f c.1)).sum := by
  have hinc {u v : ℝ} (huv : u ≤ v) : f v-f u ≤ 2*(v-u) := by
    have hd := hf.dist_le_mul v u
    simp only [Real.dist_eq,NNReal.coe_ofNat,abs_of_nonneg (sub_nonneg.mpr huv)] at hd
    exact (le_abs_self _).trans hd
  induction S generalizing a with
  | nil => simpa using sub_nonpos.mpr (hinc hab)
  | cons c S ih =>
    rw [List.pairwise_cons] at hord
    have hc := hb c (by simp)
    have hs := ih (a := c.1+c.2) hc.2.1 hord.2 (by
      intro d hd
      exact ⟨hord.1 d hd,(hb d (by simp [hd])).2⟩)
    simp only [List.map_cons,List.sum_cons]
    linarith [hinc hc.1]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem innerProfileCell_length_bounds {n : ℕ} (hn : 0 < n) (c : ℝ × ℝ) :
    c.2-2/(n : ℝ) ≤ (innerProfileCell n c).2 ∧ (innerProfileCell n c).2 ≤ c.2 := by
  exact ⟨(profileGrid_interval_bounds hn c.1 c.2).2.1,(profileGrid_interval_bounds hn c.1 c.2).1⟩
theorem innerProfileCells_ordered {n : ℕ} (hn : 0 < n) {S : List (ℝ × ℝ)}
    (hS : S.Pairwise (fun c d => c.1+c.2 ≤ d.1)) :
    (S.map (innerProfileCell n)).Pairwise (fun c d => c.1+c.2 ≤ d.1) := by
  rw [List.pairwise_map]
  apply hS.imp
  intro c d hcd
  rw [innerProfileCell_end]
  exact (profileGridRight_bounds hn (c.1+c.2)).2.trans
    (hcd.trans (profileGridLeft_bounds hn d.1).1)
theorem innerProfileCells_length_lower {n : ℕ} (hn : 0 < n) (S : List (ℝ × ℝ)) :
    (S.map Prod.snd).sum-(2/(n : ℝ))*(S.length : ℝ) ≤
      ((S.map (innerProfileCell n)).map Prod.snd).sum := by
  induction S with
  | nil => simp
  | cons c S ih =>
    have hc := (innerProfileCell_length_bounds hn c).1
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith
theorem innerProfileCells_min_length {n : ℕ} (hn : 0 < n) {τ : ℝ}
    (hmesh : 2/(n : ℝ) ≤ τ/2) {S : List (ℝ × ℝ)}
    (hmin : ∀ c ∈ S, τ ≤ c.2) :
    ∀ c ∈ S.map (innerProfileCell n), τ/2 ≤ c.2 := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  have hh := (innerProfileCell_length_bounds hn d).1
  linarith [hmin d hd]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
private theorem rounded_error_change {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {n : ℕ} (hn : 0 < n) (c : ℝ × ℝ) (hc : 0 < c.2)
    (hd : 0 < (innerProfileCell n c).2) {x : ℝ}
    (hx : x ∈ Icc (innerProfileCell n c).1
      ((innerProfileCell n c).1+(innerProfileCell n c).2)) :
    |intervalSecantError f (innerProfileCell n c).1 (innerProfileCell n c).2 x-
      intervalSecantError f c.1 c.2 x| ≤ 4/(n : ℝ) := by
  have hb := profileGrid_interval_bounds hn c.1 c.2
  have hend : profileGridLeft n c.1+(innerProfileCell n c).2 =
      profileGridRight n (c.1+c.2) := innerProfileCell_end n c
  have he := intervalSecantError_grid_stability hf c.1 hc hd hb.2.2.1
    (by rw [hend]; exact hb.2.2.2) hx
  exact he.trans_eq (by ring)
private theorem rounded_interval_subset {n : ℕ} (hn : 0 < n) (c : ℝ × ℝ) :
    Icc (innerProfileCell n c).1 ((innerProfileCell n c).1+(innerProfileCell n c).2) ⊆
      Icc c.1 (c.1+c.2) := by
  intro x hx
  rw [innerProfileCell_end] at hx
  exact ⟨(profileGridLeft_bounds hn c.1).1.trans hx.1,
    hx.2.trans (profileGridRight_bounds hn (c.1+c.2)).2⟩
theorem rounded_profile_linear_error {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {n : ℕ} (hn : 0 < n) (c : ℝ × ℝ) (hc : 0 < c.2)
    (hd : 0 < (innerProfileCell n c).2) {ε : ℝ}
    (herr : ∀ x ∈ Icc c.1 (c.1+c.2), |intervalSecantError f c.1 c.2 x| ≤ ε*c.2)
    {x : ℝ} (hx : x ∈ Icc (innerProfileCell n c).1
      ((innerProfileCell n c).1+(innerProfileCell n c).2)) :
    |intervalSecantError f (innerProfileCell n c).1 (innerProfileCell n c).2 x| ≤
      ε*c.2+4/(n : ℝ) := by
  have he := rounded_error_change hf hn c hc hd hx
  have ho := herr x (rounded_interval_subset hn c hx)
  have ht := abs_add_le
    (intervalSecantError f (innerProfileCell n c).1 (innerProfileCell n c).2 x-
      intervalSecantError f c.1 c.2 x) (intervalSecantError f c.1 c.2 x)
  rw [sub_add_cancel] at ht
  linarith
theorem rounded_profile_superlinear_error {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {n : ℕ} (hn : 0 < n) (c : ℝ × ℝ) (hc : 0 < c.2)
    (hd : 0 < (innerProfileCell n c).2) {ε : ℝ}
    (herr : ∀ x ∈ Icc c.1 (c.1+c.2), -ε*c.2 ≤ intervalSecantError f c.1 c.2 x)
    {x : ℝ} (hx : x ∈ Icc (innerProfileCell n c).1
      ((innerProfileCell n c).1+(innerProfileCell n c).2)) :
    -ε*c.2-4/(n : ℝ) ≤ intervalSecantError f (innerProfileCell n c).1 (innerProfileCell n c).2 x := by
  have he := (abs_le.mp (rounded_error_change hf hn c hc hd hx)).1
  have ho := herr x (rounded_interval_subset hn c hx)
  linarith
theorem rounded_profile_slope_error {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {n : ℕ} (hn : 0 < n) (c : ℝ × ℝ) (hc : 0 < c.2)
    (hd : 0 < (innerProfileCell n c).2) :
    |intervalSecantSlope f (innerProfileCell n c).1 (innerProfileCell n c).2-
      intervalSecantSlope f c.1 c.2| ≤ 8/((n : ℝ)*(innerProfileCell n c).2) := by
  have hb := profileGrid_interval_bounds hn c.1 c.2
  have hend : profileGridLeft n c.1+(innerProfileCell n c).2 =
      profileGridRight n (c.1+c.2) := innerProfileCell_end n c
  have he := intervalSecantSlope_grid_stability hf c.1 hc hd hb.2.2.1
    (by rw [hend]; exact hb.2.2.2)
  exact he.trans_eq (by ring)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
theorem innerProfileCell_relative_bounds {n : ℕ} (hn : 0 < n) {τ ε : ℝ}
    (_hτ : 0 < τ) (hε : 0 ≤ ε) (hmesh : 2/(n : ℝ) ≤ τ/2)
    (herror : 4/(n : ℝ) ≤ ε*(τ/2)) (c : ℝ × ℝ) (hc : τ ≤ c.2) :
    τ/2 ≤ (innerProfileCell n c).2 ∧ c.2 ≤ 2*(innerProfileCell n c).2 ∧
      ε*c.2+4/(n : ℝ) ≤ (3*ε)*(innerProfileCell n c).2 := by
  have hb := (innerProfileCell_length_bounds hn c).1
  have hmin : τ/2 ≤ (innerProfileCell n c).2 := by linarith
  have hhalf : c.2 ≤ 2*(innerProfileCell n c).2 := by linarith
  have hm1 := mul_le_mul_of_nonneg_left hhalf hε
  have hm2 := mul_le_mul_of_nonneg_left hmin hε
  exact ⟨hmin,hhalf,by nlinarith⟩
theorem rounded_profile_relative_linear {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {n : ℕ} (hn : 0 < n) {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 ≤ ε)
    (hmesh : 2/(n : ℝ) ≤ τ/2) (herror : 4/(n : ℝ) ≤ ε*(τ/2))
    (c : ℝ × ℝ) (hc : τ ≤ c.2)
    (herr : ∀ x ∈ Icc c.1 (c.1+c.2), |intervalSecantError f c.1 c.2 x| ≤ ε*c.2) :
    ∀ x ∈ Icc (innerProfileCell n c).1 ((innerProfileCell n c).1+(innerProfileCell n c).2),
      |intervalSecantError f (innerProfileCell n c).1 (innerProfileCell n c).2 x| ≤
        (3*ε)*(innerProfileCell n c).2 := by
  have hb := innerProfileCell_relative_bounds hn hτ hε hmesh herror c hc
  intro x hx
  exact (rounded_profile_linear_error hf hn c (hτ.trans_le hc)
    ((half_pos hτ).trans_le hb.1) herr hx).trans hb.2.2
theorem rounded_profile_relative_superlinear {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {n : ℕ} (hn : 0 < n) {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 ≤ ε)
    (hmesh : 2/(n : ℝ) ≤ τ/2) (herror : 4/(n : ℝ) ≤ ε*(τ/2))
    (c : ℝ × ℝ) (hc : τ ≤ c.2)
    (herr : ∀ x ∈ Icc c.1 (c.1+c.2), -ε*c.2 ≤ intervalSecantError f c.1 c.2 x) :
    ∀ x ∈ Icc (innerProfileCell n c).1 ((innerProfileCell n c).1+(innerProfileCell n c).2),
      -(3*ε)*(innerProfileCell n c).2 ≤
        intervalSecantError f (innerProfileCell n c).1 (innerProfileCell n c).2 x := by
  have hb := innerProfileCell_relative_bounds hn hτ hε hmesh herror c hc
  intro x hx
  have he := rounded_profile_superlinear_error hf hn c (hτ.trans_le hc)
    ((half_pos hτ).trans_le hb.1) herr hx
  linarith [hb.2.2]
theorem rounded_profile_uniform_slope {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {n : ℕ} (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ) (hmesh : 2/(n : ℝ) ≤ τ/2)
    (c : ℝ × ℝ) (hc : τ ≤ c.2) :
    |intervalSecantSlope f (innerProfileCell n c).1 (innerProfileCell n c).2-
      intervalSecantSlope f c.1 c.2| ≤ 16/((n : ℝ)*τ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hb := (innerProfileCell_length_bounds hn c).1
  have hd : τ/2 ≤ (innerProfileCell n c).2 := by linarith
  have he := rounded_profile_slope_error hf hn c (hτ.trans_le hc) ((half_pos hτ).trans_le hd)
  apply he.trans
  have hm := mul_le_mul_of_nonneg_left hd hnR.le
  have hr := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 8)
    (mul_pos hnR (half_pos hτ)) hm
  exact hr.trans_eq (by ring)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem clipProfilePrefix_spec {u r : ℝ} {S : List (ℝ × ℝ)}
    (hmin : ∀ c ∈ S, r ≤ c.2) {d : ℝ × ℝ} (hd : d ∈ clipProfilePrefix u r S) :
    ∃ c ∈ S, d.1 = c.1 ∧ r ≤ d.2 ∧ d.2 ≤ c.2 ∧ d.1+d.2 ≤ u := by
  induction S with
  | nil => simp [clipProfilePrefix] at hd
  | cons c S ih =>
    simp only [clipProfilePrefix] at hd
    split_ifs at hd with hend hsize
    · rcases List.mem_cons.mp hd with he | hd
      · subst d
        exact ⟨c,by simp,rfl,hmin c (by simp),le_rfl,hend⟩
      · obtain ⟨v,hv,h1,h2,h3,h4⟩ := ih (fun v hv => hmin v (by simp [hv])) hd
        exact ⟨v,by simp [hv],h1,h2,h3,h4⟩
    · have he : d = (c.1,u-c.1) := by simpa only [List.mem_singleton] using hd
      subst d
      refine ⟨c,by simp,rfl,hsize,?_,?_⟩ <;> dsimp <;> linarith
    · simp at hd
theorem clipProfilePrefix_ordered {u r H : ℝ} {S : List (ℝ × ℝ)}
    (hord : S.Pairwise (fun c d => c.1+H ≤ d.1)) (hmin : ∀ c ∈ S, r ≤ c.2) :
    (clipProfilePrefix u r S).Pairwise (fun c d => c.1+H ≤ d.1) := by
  induction S with
  | nil => simp [clipProfilePrefix]
  | cons c S ih =>
    rw [List.pairwise_cons] at hord
    simp only [clipProfilePrefix]
    split_ifs
    · rw [List.pairwise_cons]
      refine ⟨?_,ih hord.2 (fun d hd => hmin d (by simp [hd]))⟩
      intro d hd
      obtain ⟨v,hv,he,_⟩ := clipProfilePrefix_spec (fun v hv => hmin v (by simp [hv])) hd
      simpa only [he] using hord.1 v hv
    · simp
    · simp
theorem clipProfilePrefix_loss {u r b : ℝ} (hr : 0 ≤ r) (hub : u ≤ b)
    {S : List (ℝ × ℝ)} (hord : S.Pairwise (fun c d => c.1+c.2 ≤ d.1))
    (hb : ∀ c ∈ S, c.1+c.2 ≤ b ∧ 0 ≤ c.2) :
    (S.map Prod.snd).sum ≤ (clipProfilePrefix u r S |>.map Prod.snd).sum+(b-u)+r := by
  induction S with
  | nil => simp only [clipProfilePrefix,List.map_nil,List.sum_nil]; linarith
  | cons c S ih =>
    rw [List.pairwise_cons] at hord
    have hc := hb c (by simp)
    have ht := ordered_interval_length_le hc.1 hord.2 (by
      intro d hd
      exact ⟨hord.1 d hd,hb d (by simp [hd])⟩)
    simp only [clipProfilePrefix]
    split_ifs with hend hsize
    · have hi := ih hord.2 (fun d hd => hb d (by simp [hd]))
      simp only [List.map_cons,List.sum_cons]
      linarith
    · simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero]
      linarith
    · simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,zero_add]
      linarith
theorem clipProfilePrefix_length_lt {u r : ℝ} (hr : 0 < r) {S : List (ℝ × ℝ)}
    (hmin : ∀ c ∈ S, r ≤ c.2) (hex : ∃ c ∈ S, u ≤ c.1) :
    (clipProfilePrefix u r S).length < S.length := by
  induction S with
  | nil => simp at hex
  | cons c S ih =>
    simp only [clipProfilePrefix]
    split_ifs with hend hsize
    · have hex' : ∃ d ∈ S, u ≤ d.1 := by
        obtain ⟨d,hd,hu⟩ := hex
        rcases List.mem_cons.mp hd with he | hd
        · subst d
          have hm := hmin c (by simp)
          linarith
        · exact ⟨d,hd,hu⟩
      simpa only [List.length_cons] using
        Nat.succ_lt_succ (ih (fun d hd => hmin d (by simp [hd])) hex')
    · cases S with
      | nil =>
        obtain ⟨d,hd,hu⟩ := hex
        have he : d = c := by simpa only [List.mem_singleton] using hd
        subst d
        linarith
      | cons d S => simp
    · simp
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
theorem intervalSecantError_restrict_left (f : ℝ → ℝ) (a h x : ℝ)
    {k : ℝ} (hk : k ≠ 0) :
    intervalSecantError f a k x = intervalSecantError f a h x-
      intervalSecantError f a h (a+k)*((x-a)/k) := by
  unfold intervalSecantError
  unfold intervalSecantSlope
  field_simp [hk]
  ring
theorem linear_interval_restrict_left {f : ℝ → ℝ} {a h k ε : ℝ}
    (hk : 0 < k) (hkh : k ≤ h) (hε : 0 ≤ ε)
    (herr : ∀ x ∈ Icc a (a+h), |intervalSecantError f a h x| ≤ ε*h)
    {x : ℝ} (hx : x ∈ Icc a (a+k)) :
    |intervalSecantError f a k x| ≤ 2*ε*h := by
  have hr0 : 0 ≤ (x-a)/k := div_nonneg (sub_nonneg.mpr hx.1) hk.le
  have hr1 : (x-a)/k ≤ 1 := (div_le_iff₀ hk).2 (by linarith [hx.2])
  have hv := herr (a+k) ⟨by linarith,by linarith⟩
  have hx' := herr x ⟨hx.1,by linarith [hx.2]⟩
  rw [intervalSecantError_restrict_left f a h x hk.ne']
  calc
    _ ≤ |intervalSecantError f a h x|+
        |intervalSecantError f a h (a+k)*((x-a)/k)| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le
        (intervalSecantError f a h x) (-(intervalSecantError f a h (a+k)*((x-a)/k)))
    _ = |intervalSecantError f a h x|+
        |intervalSecantError f a h (a+k)| *((x-a)/k) := by
      rw [abs_mul,abs_of_nonneg hr0]
    _ ≤ ε*h+ε*h := add_le_add hx' ((mul_le_mul_of_nonneg_right hv hr0).trans
      (mul_le_of_le_one_right (mul_nonneg hε (hk.le.trans hkh)) hr1))
    _ = _ := by ring
theorem linear_interval_restrict_proportion {f : ℝ → ℝ} {a h k η : ℝ}
    (hk : 0 < k) (hkh : k ≤ h) (hη : 0 < η) (hsize : η*h ≤ k)
    (herr : ∀ x ∈ Icc a (a+h), |intervalSecantError f a h x| ≤ η^2*h)
    {x : ℝ} (hx : x ∈ Icc a (a+k)) :
    |intervalSecantError f a k x| ≤ 2*η*k := by
  have he := linear_interval_restrict_left hk hkh (sq_nonneg η) herr hx
  have hb := mul_le_mul_of_nonneg_left hsize (show 0 ≤ 2*η by positivity)
  nlinarith
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
theorem ProfileCellFamily.actual_ordered {f : ℝ → ℝ} {H r η m b : ℝ}
    {S : List (ℝ × ℝ)} (hF : ProfileCellFamily f H r η m b S) :
    S.Pairwise (fun c d => c.1+c.2 ≤ d.1) := by
  apply hF.ordered.imp_of_mem
  intro c d hc _ hcd
  exact (add_le_add le_rfl (hF.bounds c hc).2.2.2.1).trans hcd
theorem ProfileCellFamily.clip {f : ℝ → ℝ} {H r η m b u : ℝ}
    {S : List (ℝ × ℝ)} (hF : ProfileCellFamily f H r η m b S) :
    ProfileCellFamily f H r η m u (clipProfilePrefix u r S) := by
  refine ⟨clipProfilePrefix_ordered hF.ordered (fun c hc => (hF.bounds c hc).2.2.1),?_,?_⟩
  · intro d hd
    obtain ⟨c,hc,he,hmin,hsize,hend⟩ := clipProfilePrefix_spec
      (fun c hc => (hF.bounds c hc).2.2.1) hd
    have hb := hF.bounds c hc
    exact ⟨by simpa only [he] using hb.1,by simpa only [he] using hb.2.1,
      hmin,hsize.trans hb.2.2.2.1,hend⟩
  · intro d hd x hx
    obtain ⟨c,hc,he,_⟩ := clipProfilePrefix_spec (fun c hc => (hF.bounds c hc).2.2.1) hd
    simpa only [he] using hF.linear c hc x (by simpa only [he] using hx)
theorem ProfileCellFamily.active_linear {f : ℝ → ℝ} {H η m b : ℝ}
    {S : List (ℝ × ℝ)} (hη : 0 < η) (hH : 0 < H)
    (hF : ProfileCellFamily f H (η*H) η m b S) {c : ℝ × ℝ} (hc : c ∈ S) :
    ∀ x ∈ Icc c.1 (c.1+c.2), |intervalSecantError f c.1 c.2 x| ≤ (2*η)*c.2 := by
  have hb := hF.bounds c hc
  have hcpos : 0 < c.2 := lt_of_lt_of_le (mul_pos hη hH) hb.2.2.1
  exact fun x hx => linear_interval_restrict_proportion hcpos hb.2.2.2.1 hη hb.2.2.1
    (hF.linear c hc) hx
theorem StructuredProfilePieces.nil (f : ℝ → ℝ) (r θ s b : ℝ) :
    StructuredProfilePieces f r θ s b [] := by
  constructor <;> simp
theorem StructuredProfilePieces.append_interval {f : ℝ → ℝ} {r θ s a b : ℝ}
    {S : List (ℝ × ℝ)} (hS : StructuredProfilePieces f r θ s a S) (c : ℝ × ℝ)
    (hc0 : a ≤ c.1) (hcb : c.1+c.2 ≤ b) (hcr : r ≤ c.2) (hca : 0 ≤ c.1)
    (halt : (s ≤ intervalSecantSlope f c.1 c.2 ∧
      ∀ x ∈ Icc c.1 (c.1+c.2), |intervalSecantError f c.1 c.2 x| ≤ θ*c.2) ∨
    (intervalSecantSlope f c.1 c.2 = s ∧
      ∀ x ∈ Icc c.1 (c.1+c.2), -θ*c.2 ≤ intervalSecantError f c.1 c.2 x))
    (hcpos : 0 ≤ c.2) : StructuredProfilePieces f r θ s b (S++[c]) := by
  constructor
  · rw [List.pairwise_append]
    refine ⟨hS.ordered,by simp,?_⟩
    intro d hd e he
    have hec : e = c := by simpa only [List.mem_singleton] using he
    subst e
    exact (hS.bounds d hd).2.1.trans hc0
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · have hb := hS.bounds d hd
      exact ⟨hb.1,hb.2.1.trans (by linarith),hb.2.2⟩
    · have he : d = c := by simpa only [List.mem_singleton] using hd
      subst d
      exact ⟨hca,hcb,hcr⟩
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hS.alternatives d hd
    · have he : d = c := by simpa only [List.mem_singleton] using hd
      subst d
      exact halt
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
theorem rounded_structured_profile_pieces {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {n : ℕ} (hn : 0 < n) {τ ε s : ℝ} (hτ : 0 < τ) (hε : 0 ≤ ε)
    (hmesh : 2/(n : ℝ) ≤ τ/2) (herror : 4/(n : ℝ) ≤ ε*(τ/2))
    {S : List (ℝ × ℝ)} (hS : StructuredProfilePieces f τ ε s 1 S) :
    (S.map (innerProfileCell n)).Pairwise (fun c d => c.1+c.2 ≤ d.1) ∧
    ∀ c ∈ S.map (innerProfileCell n),
      0 ≤ c.1 ∧ c.1+c.2 ≤ 1 ∧ τ/2 ≤ c.2 ∧
      s-16/((n : ℝ)*τ) ≤ intervalSecantSlope f c.1 c.2 ∧
      ((∀ x ∈ Icc c.1 (c.1+c.2), |intervalSecantError f c.1 c.2 x| ≤ (3*ε)*c.2) ∨
       (intervalSecantSlope f c.1 c.2 ≤ s+16/((n : ℝ)*τ) ∧
        ∀ x ∈ Icc c.1 (c.1+c.2), -(3*ε)*c.2 ≤ intervalSecantError f c.1 c.2 x)) := by
  refine ⟨innerProfileCells_ordered hn hS.ordered,?_⟩
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  have hb := hS.bounds d hd
  have hrel := innerProfileCell_relative_bounds hn hτ hε hmesh herror d hb.2.2
  have hslope := abs_le.mp (rounded_profile_uniform_slope hf hn hτ hmesh d hb.2.2)
  refine ⟨hb.1.trans (profileGridLeft_bounds hn d.1).1,?_,hrel.1,?_,?_⟩
  · rw [innerProfileCell_end]
    exact (profileGridRight_bounds hn (d.1+d.2)).2.trans hb.2.1
  · rcases hS.alternatives d hd with hlin | hsup
    · linarith [hlin.1]
    · rw [hsup.1] at hslope
      linarith
  · rcases hS.alternatives d hd with hlin | hsup
    · exact Or.inl (rounded_profile_relative_linear hf hn hτ hε hmesh herror d hb.2.2 hlin.2)
    · refine Or.inr ⟨?_,rounded_profile_relative_superlinear hf hn hτ hε hmesh herror d hb.2.2 hsup.2⟩
      rw [hsup.1] at hslope
      linarith
theorem innerProfileCell_integer_endpoints {n : ℕ} (hn : 0 < n) (c : ℝ × ℝ)
    (ha : 0 ≤ c.1) (hb : c.1+c.2 ≤ 1) (hd : 0 < (innerProfileCell n c).2) :
    ∃ i j : ℤ, 0 ≤ i ∧ i < j ∧ j ≤ (n : ℤ) ∧
      (innerProfileCell n c).1 = (i : ℝ)/(n : ℝ) ∧
      (innerProfileCell n c).1+(innerProfileCell n c).2 = (j : ℝ)/(n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let i : ℤ := ⌈(n : ℝ)*c.1⌉
  let j : ℤ := ⌊(n : ℝ)*(c.1+c.2)⌋
  have hi : (n : ℝ)*(innerProfileCell n c).1 = (i : ℝ) := by
    change (n : ℝ)*((i : ℝ)/(n : ℝ)) = i
    exact mul_div_cancel₀ _ hnR.ne'
  have hj : (n : ℝ)*((innerProfileCell n c).1+(innerProfileCell n c).2) = (j : ℝ) := by
    rw [innerProfileCell_end]
    change (n : ℝ)*((j : ℝ)/(n : ℝ)) = j
    exact mul_div_cancel₀ _ hnR.ne'
  have ha' : 0 ≤ (innerProfileCell n c).1 := ha.trans (profileGridLeft_bounds hn c.1).1
  have hb' : (innerProfileCell n c).1+(innerProfileCell n c).2 ≤ 1 := by
    rw [innerProfileCell_end]
    exact (profileGridRight_bounds hn (c.1+c.2)).2.trans hb
  have hi0 : (0 : ℝ) ≤ i := by rw [← hi]; positivity
  have hij : (i : ℝ) < j := by rw [← hi,← hj]; nlinarith [mul_pos hnR hd]
  have hjn : (j : ℝ) ≤ n := by
    rw [← hj]
    nlinarith [mul_le_mul_of_nonneg_left hb' hnR.le]
  refine ⟨i,j,by exact_mod_cast hi0,by exact_mod_cast hij,by exact_mod_cast hjn,rfl,?_⟩
  rw [innerProfileCell_end]
  rfl
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
theorem blockDepth_multiple {m j B : ℕ} (hj : j ≤ m) :
    blockDepth (m*B) B (m-j) = j*B := by
  dsimp only [blockDepth]
  rw [Nat.sub_mul]
  exact Nat.sub_sub_self (Nat.mul_le_mul_right B hj)
theorem normalized_blockDepth {m j B : ℕ} (hm : 0 < m) (hB : 0 < B) (hj : j ≤ m) :
    (blockDepth (m*B) B (m-j) : ℝ)/(m*B : ℕ) = (j : ℝ)/m := by
  rw [blockDepth_multiple hj]
  push_cast
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hB' : (B : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB).ne'
  field_simp
theorem innerProfileCell_natural_endpoints {n : ℕ} (hn : 0 < n) (c : ℝ × ℝ)
    (ha : 0 ≤ c.1) (hb : c.1+c.2 ≤ 1) (hd : 0 < (innerProfileCell n c).2) :
    ∃ i j : ℕ, i < j ∧ j ≤ n ∧
      (innerProfileCell n c).1 = (i : ℝ)/(n : ℝ) ∧
      (innerProfileCell n c).1+(innerProfileCell n c).2 = (j : ℝ)/(n : ℝ) := by
  obtain ⟨i,j,hi,hij,hjn,ha',hb'⟩ := innerProfileCell_integer_endpoints hn c ha hb hd
  have hj : 0 ≤ j := hi.trans hij.le
  have hiR : (i.toNat : ℝ) = (i : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hi
  have hjR : (j.toNat : ℝ) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj
  refine ⟨i.toNat,j.toNat,?_,?_,?_,?_⟩
  · omega
  · omega
  · rw [hiR]
    exact ha'
  · rw [hjR]
    exact hb'
theorem innerProfileCell_block_endpoints {m B : ℕ} (hm : 0 < m) (hB : 0 < B)
    (c : ℝ × ℝ) (ha : 0 ≤ c.1) (hb : c.1+c.2 ≤ 1)
    (hd : 0 < (innerProfileCell m c).2) :
    ∃ i j : ℕ, j < i ∧ i ≤ m ∧
      (innerProfileCell m c).1 = (blockDepth (m*B) B i : ℝ)/(m*B : ℕ) ∧
      (innerProfileCell m c).1+(innerProfileCell m c).2 =
        (blockDepth (m*B) B j : ℝ)/(m*B : ℕ) := by
  obtain ⟨a,b,hab,hbm,ha',hb'⟩ := innerProfileCell_natural_endpoints hm c ha hb hd
  refine ⟨m-a,m-b,by omega,Nat.sub_le _ _,?_,?_⟩
  · rw [normalized_blockDepth hm hB (hab.le.trans hbm)]
    exact ha'
  · rw [normalized_blockDepth hm hB hbm]
    exact hb'
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer
open Regularization
theorem OrderedBlockIntervals.of_pairwise {i j : ℕ} {R : List (ℕ × ℕ)}
    (hji : j ≤ i) (hp : R.Pairwise (fun c d => d.1 ≤ c.2))
    (hb : ∀ c ∈ R, j ≤ c.2 ∧ c.2 ≤ c.1 ∧ c.1 ≤ i) :
    OrderedBlockIntervals i j R := by
  induction R generalizing i with
  | nil => exact hji
  | cons c R ih =>
    have hh := hb c (by simp)
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hp
    refine ⟨hh.2.2,hh.2.1,ih hh.1 htail ?_⟩
    intro d hd
    have hd' := hb d (by simp [hd])
    exact ⟨hd'.1,hd'.2.1,hhead d hd⟩
theorem normalized_blockDepth_le_imp {m B i j : ℕ} (hm : 0 < m) (hB : 0 < B)
    (hi : i ≤ m) (hj : j ≤ m)
    (h : (blockDepth (m*B) B i:ℝ)/(m*B:ℕ) ≤ (blockDepth (m*B) B j:ℝ)/(m*B:ℕ)) :
    j ≤ i := by
  have hN : (0:ℝ) < (m*B:ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hm hB)
  have hh := (div_le_div_iff_of_pos_right hN).mp h
  have hiB : i*B ≤ m*B := Nat.mul_le_mul_right B hi
  have hjB : j*B ≤ m*B := Nat.mul_le_mul_right B hj
  simp only [blockDepth,Nat.cast_sub hiB,Nat.cast_sub hjB,Nat.cast_mul] at hh
  have hB' : (0:ℝ) < B := Nat.cast_pos.mpr hB
  have hji : (j:ℝ) ≤ i := by nlinarith only [hh,hB']
  exact_mod_cast hji
theorem exists_rounded_block_interval_map {m B : ℕ} (hm : 0 < m) (hB : 0 < B)
    (S : List (ℝ × ℝ))
    (hbound : ∀ c ∈ S, 0 ≤ c.1 ∧ c.1+c.2 ≤ 1)
    (hpos : ∀ c ∈ S, 0 < (innerProfileCell m c).2)
    (hordered : (S.map (innerProfileCell m)).Pairwise (fun c d => c.1+c.2 ≤ d.1)) :
    ∃ I : (ℝ × ℝ) → (ℕ × ℕ),
      (∀ c ∈ S, (I c).2 < (I c).1 ∧ (I c).1 ≤ m ∧
        (innerProfileCell m c).1 = (blockDepth (m*B) B (I c).1:ℝ)/(m*B:ℕ) ∧
        (innerProfileCell m c).1+(innerProfileCell m c).2 =
          (blockDepth (m*B) B (I c).2:ℝ)/(m*B:ℕ)) ∧
      (S.map I).Pairwise (fun c d => d.1 ≤ c.2) ∧ OrderedBlockIntervals m 0 (S.map I) := by
  classical
  have hex (c : ℝ × ℝ) (hc : c ∈ S) : ∃ r : ℕ × ℕ,
      r.2 < r.1 ∧ r.1 ≤ m ∧
      (innerProfileCell m c).1 = (blockDepth (m*B) B r.1:ℝ)/(m*B:ℕ) ∧
      (innerProfileCell m c).1+(innerProfileCell m c).2 =
        (blockDepth (m*B) B r.2:ℝ)/(m*B:ℕ) := by
    obtain ⟨i,j,hji,hi,ha,hb⟩ := innerProfileCell_block_endpoints hm hB c
      (hbound c hc).1 (hbound c hc).2 (hpos c hc)
    exact ⟨(i,j),hji,hi,ha,hb⟩
  let I := fun c => if hc : c ∈ S then Classical.choose (hex c hc) else (0,0)
  have hI (c : ℝ × ℝ) (hc : c ∈ S) :
      (I c).2 < (I c).1 ∧ (I c).1 ≤ m ∧
      (innerProfileCell m c).1 = (blockDepth (m*B) B (I c).1:ℝ)/(m*B:ℕ) ∧
      (innerProfileCell m c).1+(innerProfileCell m c).2 =
        (blockDepth (m*B) B (I c).2:ℝ)/(m*B:ℕ) := by
    simpa only [I,dif_pos hc] using Classical.choose_spec (hex c hc)
  have hp : (S.map I).Pairwise (fun c d => d.1 ≤ c.2) := by
    apply List.pairwise_map.mpr
    apply (List.pairwise_map.mp hordered).imp_of_mem
    intro c d hc hd hcd
    have hc' := hI c hc
    have hd' := hI d hd
    rw [hc'.2.2.2,hd'.2.2.1] at hcd
    exact normalized_blockDepth_le_imp hm hB (hc'.1.le.trans hc'.2.1) hd'.2.1 hcd
  refine ⟨I,hI,hp,OrderedBlockIntervals.of_pairwise (Nat.zero_le _) hp ?_⟩
  intro r hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  exact ⟨Nat.zero_le _,(hI c hc).1.le,(hI c hc).2.1⟩
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Regularization
theorem exists_half_block_length {m B i j : ℕ} (hB : Even B) :
    ∃ n : ℕ, blockDepth (m*B) B j-blockDepth (m*B) B i = 2*n := by
  have sub_even {a b : ℕ} (ha : Even a) (hb : Even b) : Even (a-b) := by
    rcases le_total b a with h | h
    · exact (Nat.even_sub h).2 ⟨fun _ => hb,fun _ => ha⟩
    · simp [Nat.sub_eq_zero_of_le h]
  have hN : Even (m*B) := hB.mul_left m
  have hi : Even (blockDepth (m*B) B i) := by
    dsimp [blockDepth]
    exact sub_even hN (hB.mul_left i)
  have hj : Even (blockDepth (m*B) B j) := by
    dsimp [blockDepth]
    exact sub_even hN (hB.mul_left j)
  obtain ⟨n,hn⟩ := sub_even hj hi
  exact ⟨n,by omega⟩
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
theorem scaled_intervalSecantError (g : ℝ → ℝ) {N : ℝ} (hN : N ≠ 0)
    (a b x : ℝ) :
    N*intervalSecantError (fun t => g (N*t)) (a/N) ((b-a)/N) (x/N) =
      N*(g x-g a)-intervalSecantSlope (fun t => g (N*t)) (a/N) ((b-a)/N)*(x-a) := by
  unfold intervalSecantError
  dsimp only
  rw [mul_div_cancel₀ _ hN,mul_div_cancel₀ _ hN]
  field_simp
theorem normalized_chord_lower (g : ℝ → ℝ) {N : ℝ} (hN : 0 < N)
    {a b x s ε : ℝ} (hx : a ≤ x ∧ x ≤ b)
    (hs : s ≤ intervalSecantSlope (fun t => g (N*t)) (a/N) ((b-a)/N))
    (herr : ∀ t ∈ Icc (a/N) (b/N), -ε*((b-a)/N) ≤
      intervalSecantError (fun u => g (N*u)) (a/N) ((b-a)/N) t) :
    s*(x-a)-ε*(b-a) ≤ N*(g x-g a) := by
  have hx' : x/N ∈ Icc (a/N) (b/N) :=
    ⟨(div_le_div_iff_of_pos_right hN).2 hx.1,(div_le_div_iff_of_pos_right hN).2 hx.2⟩
  have he := mul_le_mul_of_nonneg_left (herr _ hx') hN.le
  rw [scaled_intervalSecantError g hN.ne'] at he
  have hcancel : N*(-ε*((b-a)/N)) = -ε*(b-a) := by field_simp
  rw [hcancel] at he
  have hm := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hx.1)
  linarith
theorem normalized_chord_upper (g : ℝ → ℝ) {N : ℝ} (hN : 0 < N)
    {a b x s ε : ℝ} (hx : a ≤ x ∧ x ≤ b)
    (hs : intervalSecantSlope (fun t => g (N*t)) (a/N) ((b-a)/N) ≤ s)
    (herr : ∀ t ∈ Icc (a/N) (b/N),
      intervalSecantError (fun u => g (N*u)) (a/N) ((b-a)/N) t ≤ ε*((b-a)/N)) :
    N*(g x-g a) ≤ s*(x-a)+ε*(b-a) := by
  have hx' : x/N ∈ Icc (a/N) (b/N) :=
    ⟨(div_le_div_iff_of_pos_right hN).2 hx.1,(div_le_div_iff_of_pos_right hN).2 hx.2⟩
  have he := mul_le_mul_of_nonneg_left (herr _ hx') hN.le
  rw [scaled_intervalSecantError g hN.ne'] at he
  have hcancel : N*(ε*((b-a)/N)) = ε*(b-a) := by field_simp
  rw [hcancel] at he
  have hm := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hx.1)
  linarith
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
private theorem profileHighLength_cons (f : ℝ → ℝ) (u : ℝ) (c : ℝ × ℝ)
    (S : List (ℝ × ℝ)) :
    profileHighLength f u (c::S) =
      (if u ≤ intervalSecantSlope f c.1 c.2 then c.2 else 0)+profileHighLength f u S := by
  by_cases hc : u ≤ intervalSecantSlope f c.1 c.2 <;> simp [profileHighLength,hc]
theorem profile_increment_le_high_length {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    (u : ℝ) (S : List (ℝ × ℝ)) (hpos : ∀ c ∈ S, 0 < c.2) :
    (S.map (fun c => f (c.1+c.2)-f c.1)).sum ≤
      u*(S.map Prod.snd).sum+(2-u)*profileHighLength f u S := by
  induction S with
  | nil => simp [profileHighLength]
  | cons c S ih =>
    have hp := hpos c (by simp)
    have ht := ih (fun d hd => hpos d (by simp [hd]))
    have he : f (c.1+c.2)-f c.1 = intervalSecantSlope f c.1 c.2*c.2 := by
      unfold intervalSecantSlope
      rw [div_mul_cancel₀ _ hp.ne']
    have hbound := (le_abs_self (intervalSecantSlope f c.1 c.2)).trans
      (intervalSecantSlope_abs_le hf c.1 hp)
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,profileHighLength_cons]
    by_cases hc : u ≤ intervalSecantSlope f c.1 c.2
    · rw [if_pos hc]
      have hm := mul_le_mul_of_nonneg_right hbound hp.le
      rw [← he] at hm
      nlinarith
    · rw [if_neg hc]
      have hm := mul_le_mul_of_nonneg_right (le_of_not_ge hc) hp.le
      rw [← he] at hm
      nlinarith
theorem structured_profile_high_length_lower {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {r θ s u t m κ ε : ℝ} (hr : 0 < r) (hm : 0 < m) (hu : 0 ≤ u)
    {S : List (ℝ × ℝ)} (hS : StructuredProfilePieces f r θ s m S)
    (hf0 : f 0 = 0) (hfm : t*m-ε*m ≤ f m)
    (hcover : m*(1-κ) ≤ (S.map Prod.snd).sum) :
    (t-u-ε-2*κ)*m ≤ (2-u)*profileHighLength f u S := by
  have hb : ∀ c ∈ S, 0 ≤ c.1 ∧ c.1+c.2 ≤ m ∧ 0 ≤ c.2 := by
    intro c hc
    have h := hS.bounds c hc
    exact ⟨h.1,h.2.1,hr.le.trans h.2.2⟩
  have hlen := ordered_interval_length_le hm.le hS.ordered hb
  have hinc := ordered_profile_increment_lower hf hm.le hS.ordered hb
  have hup := profile_increment_le_high_length hf u S (by
    intro c hc
    exact hr.trans_le (hS.bounds c hc).2.2)
  rw [hf0,sub_zero] at hinc
  have hw := mul_le_mul_of_nonneg_left hlen hu
  nlinarith
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem profileHighLength_eq_sum (f : ℝ → ℝ) (u : ℝ) (S : List (ℝ × ℝ)) :
    profileHighLength f u S =
      (S.map fun c => if u ≤ intervalSecantSlope f c.1 c.2 then c.2 else 0).sum := by
  induction S with
  | nil => simp [profileHighLength]
  | cons c S ih =>
    by_cases hc : u ≤ intervalSecantSlope f c.1 c.2 <;>
      simp [profileHighLength,hc,← ih]
theorem rounded_profile_high_length_lower {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {n : ℕ} (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ) (hmesh : 2/(n:ℝ) ≤ τ/2)
    (S : List (ℝ × ℝ)) (hmin : ∀ c ∈ S, τ ≤ c.2) (u : ℝ) :
    profileHighLength f u S-(2/(n:ℝ))*(S.length:ℝ) ≤
      profileHighLength f (u-16/((n:ℝ)*τ)) (S.map (innerProfileCell n)) := by
  have hpoint (c : ℝ × ℝ) (hc : c ∈ S) :
      (if u ≤ intervalSecantSlope f c.1 c.2 then c.2 else 0)-2/(n:ℝ) ≤
        if u-16/((n:ℝ)*τ) ≤ intervalSecantSlope f (innerProfileCell n c).1 (innerProfileCell n c).2
          then (innerProfileCell n c).2 else 0 := by
    have hslope := (abs_le.mp (rounded_profile_uniform_slope hf hn hτ hmesh c (hmin c hc))).1
    have hlength := (innerProfileCell_length_bounds hn c).1
    have hpos : 0 < (innerProfileCell n c).2 := by
      have hh := hmin c hc
      linarith
    by_cases hu : u ≤ intervalSecantSlope f c.1 c.2
    · have hu' : u-16/((n:ℝ)*τ) ≤
          intervalSecantSlope f (innerProfileCell n c).1 (innerProfileCell n c).2 := by linarith
      simpa only [if_pos hu,if_pos hu'] using hlength
    · rw [if_neg hu]
      split_ifs <;> have hnonneg : (0:ℝ) ≤ 2/(n:ℝ) := by positivity
      all_goals linarith
  rw [profileHighLength_eq_sum,profileHighLength_eq_sum,List.map_map]
  induction S with
  | nil => simp
  | cons c S ih =>
    have hh := hpoint c (by simp)
    have ht := ih (fun d hd => hmin d (by simp [hd])) (fun d hd => hpoint d (by simp [hd]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,Function.comp_apply]
    linarith
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Regularization
theorem list_prod_two_rpow {α : Type} (S : List α) (e : α → ℝ) :
    (S.map fun c => (2:ℝ)^(e c)).prod = (2:ℝ)^((S.map e).sum) := by
  induction S with
  | nil => simp
  | cons c S ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,ih]
    exact (Real.rpow_add (by norm_num) _ _).symm
theorem profileEndpointBound_ordered_power {N B K : ℕ} {L : Finset (CellPath 2)}
    (hL : L ⊆ cubePaths 2 N) (f : CellPath 2 → List ℕ) (p : CellPath 2)
    (Q : DyadicCube 2) (hQ : Q.side = 1) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (R : List (ℕ × ℕ)) (i j : ℕ) (hR : OrderedBlockIntervals i j R) (hi : i ≤ K)
    (e : ℕ × ℕ → ℝ) (W : ℕ → ℝ) (hW : ∀ k, 1 ≤ W k) (hWmono : Monotone W)
    (hWstep : ∀ k, W (k+1) = profileStepBudget (4*(N+2)+11:ℕ)
      ((2:ℝ)^(3*K)*((2*B+1:ℕ):ℝ)^K) (W k))
    (hbase : ∀ c ∈ R, ProfileEndpointBound N B K L f p Q c.1 c.2 s (W (2*R.length)) ((2:ℝ)^(e c)))
    {target loss : ℝ} (hgain : target+loss ≤ (R.map e).sum)
    (hcost : (43264*((4*(N+2)+11:ℕ):ℝ)^4)^(2*R.length) ≤ (2:ℝ)^loss) :
    ProfileEndpointBound N B K L f p Q i j s (W 0) ((2:ℝ)^target) := by
  have hh := profileEndpointBound_ordered_intervals hL f p Q hQ hs hs1 R i j hR hi
    (fun c => (2:ℝ)^(e c)) (fun _ _ => by positivity) W hW hWmono hWstep hbase
  apply hh.mono_value
  apply (le_div_iff₀ (show 0 < (43264*((4*(N+2)+11:ℕ):ℝ)^4)^(2*R.length) by positivity)).2
  calc
    _ ≤ (2:ℝ)^target*(2:ℝ)^loss := mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = (2:ℝ)^(target+loss) := (Real.rpow_add (by norm_num) _ _).symm
    _ ≤ (2:ℝ)^((R.map e).sum) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hgain
    _ = _ := (list_prod_two_rpow R e).symm
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem profile_gain_exponent_sum (S : List (ℝ × ℝ)) (f : ℝ → ℝ) (u s η a loss N : ℝ) :
    (S.map (profileGainExponent f u s η a loss N)).sum =
      N*((s-a)*(S.map Prod.snd).sum+η*profileHighLength f u S-loss*(S.length:ℝ)) := by
  rw [profileHighLength_eq_sum]
  induction S with
  | nil => simp
  | cons c S ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [ih]
    dsimp [profileGainExponent]
    ring
theorem profile_gain_exponent_lower (S : List (ℝ × ℝ)) (f : ℝ → ℝ)
    {u s η a loss N κ h J target : ℝ} (hN : 0 ≤ N) (hs : 0 ≤ s)
    (hη : 0 ≤ η) (ha : 0 ≤ a) (hloss : 0 ≤ loss)
    (hcover : 1-κ ≤ (S.map Prod.snd).sum) (hlength : (S.map Prod.snd).sum ≤ 1)
    (hhigh : h ≤ profileHighLength f u S) (hcount : (S.length:ℝ) ≤ J)
    (hgap : target ≤ s*(1-κ)+η*h-a-loss*J) :
    target*N ≤ (S.map (profileGainExponent f u s η a loss N)).sum := by
  rw [profile_gain_exponent_sum]
  have hbase := mul_le_mul_of_nonneg_left hcover hs
  have herror := mul_le_mul_of_nonneg_left hlength ha
  have hbonus := mul_le_mul_of_nonneg_left hhigh hη
  have htotal := mul_le_mul_of_nonneg_left hcount hloss
  have hsum : target ≤ (s-a)*(S.map Prod.snd).sum+
      η*profileHighLength f u S-loss*(S.length:ℝ) := by
    nlinarith only [hgap,hbase,herror,hbonus,htotal]
  simpa only [mul_comm N] using mul_le_mul_of_nonneg_right hsum hN
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
theorem blockProfileCell_eq_of_endpoints {N B : ℕ} {r : ℕ × ℕ} {c : ℝ × ℝ}
    (ha : c.1 = (blockDepth N B r.1:ℝ)/N)
    (hb : c.1+c.2 = (blockDepth N B r.2:ℝ)/N) : c = blockProfileCell N B r := by
  apply Prod.ext ha
  change c.2 = ((blockDepth N B r.2:ℝ)-(blockDepth N B r.1:ℝ))/N
  calc
    c.2 = (blockDepth N B r.2:ℝ)/N-(blockDepth N B r.1:ℝ)/N := by linarith only [ha,hb]
    _ = _ := by ring
theorem rounded_block_gain_sum {m B : ℕ} (S : List (ℝ × ℝ))
    (I : (ℝ × ℝ) → (ℕ × ℕ))
    (hI : ∀ c ∈ S,
      (innerProfileCell m c).1 = (blockDepth (m*B) B (I c).1:ℝ)/(m*B:ℕ) ∧
      (innerProfileCell m c).1+(innerProfileCell m c).2 =
        (blockDepth (m*B) B (I c).2:ℝ)/(m*B:ℕ))
    (g : ℝ → ℝ) (u s η a loss N : ℝ) :
    ((S.map I).map fun r => profileGainExponent g u s η a loss N (blockProfileCell (m*B) B r)).sum =
      ((S.map (innerProfileCell m)).map (profileGainExponent g u s η a loss N)).sum := by
  rw [List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro c hc
  dsimp only [Function.comp_apply]
  rw [blockProfileCell_eq_of_endpoints (hI c hc).1 (hI c hc).2]
theorem blockProfileCell_chord_lower (g : ℝ → ℝ) {N B i j : ℕ} (hN : 0 < N)
    {s ε : ℝ}
    (hs : s ≤ intervalSecantSlope (fun x => g ((N:ℝ)*x))
      (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2)
    (herr : ∀ x ∈ Icc (blockProfileCell N B (i,j)).1
        ((blockProfileCell N B (i,j)).1+(blockProfileCell N B (i,j)).2),
      -ε*(blockProfileCell N B (i,j)).2 ≤ intervalSecantError (fun u => g ((N:ℝ)*u))
        (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2 x) :
    ∀ k, j ≤ k → k ≤ i →
      s*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))-
        ε*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ)) ≤
          (N:ℝ)*(g (blockDepth N B k)-g (blockDepth N B i)) := by
  intro k hjk hki
  apply normalized_chord_lower g (Nat.cast_pos.mpr hN)
    ⟨Nat.cast_le.mpr (blockDepth_antitone N B hki),
      Nat.cast_le.mpr (blockDepth_antitone N B hjk)⟩ hs
  intro x hx
  apply herr x
  change (blockDepth N B i:ℝ)/N ≤ x ∧
    x ≤ (blockDepth N B i:ℝ)/N+((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))/N
  rw [show (blockDepth N B i:ℝ)/N+((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))/N =
    (blockDepth N B j:ℝ)/N by ring]
  exact hx
theorem blockProfileCell_chord_upper (g : ℝ → ℝ) {N B i j : ℕ} (hN : 0 < N)
    {s ε : ℝ}
    (hs : intervalSecantSlope (fun x => g ((N:ℝ)*x))
      (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2 ≤ s)
    (herr : ∀ x ∈ Icc (blockProfileCell N B (i,j)).1
        ((blockProfileCell N B (i,j)).1+(blockProfileCell N B (i,j)).2),
      intervalSecantError (fun u => g ((N:ℝ)*u))
        (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2 x ≤
          ε*(blockProfileCell N B (i,j)).2) :
    ∀ k, j ≤ k → k ≤ i →
      (N:ℝ)*(g (blockDepth N B k)-g (blockDepth N B i)) ≤
        s*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))+
          ε*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ)) := by
  intro k hjk hki
  apply normalized_chord_upper g (Nat.cast_pos.mpr hN)
    ⟨Nat.cast_le.mpr (blockDepth_antitone N B hki),
      Nat.cast_le.mpr (blockDepth_antitone N B hjk)⟩ hs
  intro x hx
  apply herr x
  change (blockDepth N B i:ℝ)/N ≤ x ∧
    x ≤ (blockDepth N B i:ℝ)/N+((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))/N
  rw [show (blockDepth N B i:ℝ)/N+((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))/N =
    (blockDepth N B j:ℝ)/N by ring]
  exact hx
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
theorem profileEndpointBound_normal {N B K : ℕ} (hN : 0 < N)
    {L : Finset (CellPath 2)} (hL : L ⊆ cubePaths 2 N)
    (f : CellPath 2 → List ℕ) (p : CellPath 2) (Q : DyadicCube 2) (hQ : Q.side = 1)
    {i j : ℕ} (hji : j ≤ i) (hi : i ≤ K) {s A W : ℝ}
    (hs : 0 ≤ s) (hA : 0 ≤ A) (hW : 1 ≤ W)
    (hprofile : ∀ k, j ≤ k → k ≤ i → let F := blockLabel L N B f K
      s*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))-A ≤
        (N:ℝ)*(regularizedProfile L F N B K p (blockDepth N B k)-
          regularizedProfile L F N B K p (blockDepth N B i))) :
    let D := blockDepth N B j-blockDepth N B i+2
    let C := (49*(((2:ℝ)^(i+j)*(2:ℝ)^A)*((2:ℝ)^B)^s)*4^s)*(W*(2:ℝ)^(2*i+2*j))
    let H := max 1 (max W ((max 1 C)*4^s))
    ProfileEndpointBound N B K L f p Q i j s W
      ((1/(2:ℝ)^D)^(-s)/(W*H*80^s*(1+H*planarCriticalConstant D s))) := by
  let D := blockDepth N B j-blockDepth N B i+2
  let C := (49*(((2:ℝ)^(i+j)*(2:ℝ)^A)*((2:ℝ)^B)^s)*4^s)*(W*(2:ℝ)^(2*i+2*j))
  let H := max 1 (max W ((max 1 C)*4^s))
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcrit : 0 ≤ planarCriticalConstant D s := by unfold planarCriticalConstant; positivity
  have hcost : 0 < W*H*80^s*(1+H*planarCriticalConstant D s) := by positivity
  dsimp only
  intro L' g q a₀ r₀ hL' C₀ S hsub hmass ha₀ p₀ hp₀ m hm V Z hV
  have hh := blockClass_parent_quarter_normal_ratio hN hL hL' B f g K p q r₀
    hsub (zero_le_one.trans hW) hmass Q hQ hji hi ha₀ hp₀ hs hA hprofile m W hm V
    (fun x hx => ⟨(hV x hx).1,(hV x hx).2.1,(hV x hx).2.2.1,
      (hV x hx).2.2.2.2.1,fun l hl => ((hV x hx).2.2.2.2.2 l hl).2⟩)
  apply (div_le_iff₀ hcost).2
  convert hh using 1 <;> (first | rfl | ring)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Regularization
theorem planarCriticalConstant_le_depth {s : ℝ} (hs : s ≤ 1) {D N : ℕ} (hD : D ≤ N+2) :
    planarCriticalConstant D s ≤ 7*((N:ℝ)+3) := by
  have h2 : (2:ℝ)^s ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hs
  have hD' : (D:ℝ) ≤ N+2 := by exact_mod_cast hD
  calc
    _ ≤ 1+2*(1+(D:ℝ)*2) := by unfold planarCriticalConstant; gcongr
    _ ≤ _ := by linarith
theorem planar_normal_cost_bound {s H W E : ℝ} {D N : ℕ}
    (hs : s ≤ 1) (hD : D ≤ N+2) (hH : 1 ≤ H) (hW : 1 ≤ W) (hE : 1 ≤ E)
    (hHE : H ≤ E) (hWE : W ≤ E) :
    W*H*80^s*(1+H*planarCriticalConstant D s) ≤ 640*E^3*((N:ℝ)+3) := by
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have hE0 : 0 ≤ E := zero_le_one.trans hE
  have h80 : (80:ℝ)^s ≤ 80 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 80) hs
  have hcrit := planarCriticalConstant_le_depth hs hD
  have hcrit0 : 0 ≤ planarCriticalConstant D s := by unfold planarCriticalConstant; positivity
  have hparent : 1+H*planarCriticalConstant D s ≤ 8*E*((N:ℝ)+3) := by
    have hprod : H*planarCriticalConstant D s ≤ E*(7*((N:ℝ)+3)) :=
      mul_le_mul hHE hcrit (by unfold planarCriticalConstant; positivity) hE0
    have hlarge : 1 ≤ E*((N:ℝ)+3) := one_le_mul_of_one_le_of_one_le hE
      (by have := Nat.cast_nonneg (α := ℝ) N; linarith)
    nlinarith only [hprod,hlarge]
  calc
    _ ≤ E*E*80*(8*E*((N:ℝ)+3)) := by gcongr
    _ = _ := by ring
theorem profileEndpointBound_normal_budget {N B K : ℕ} (hN : 0 < N)
    {L : Finset (CellPath 2)} (hL : L ⊆ cubePaths 2 N)
    (f : CellPath 2 → List ℕ) (p : CellPath 2) (Q : DyadicCube 2) (hQ : Q.side = 1)
    {i j : ℕ} (hji : j ≤ i) (hi : i ≤ K) {s A W E : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hA : 0 ≤ A) (hW : 1 ≤ W) (hE : 1 ≤ E) (hWE : W ≤ E)
    (hprofile : ∀ k, j ≤ k → k ≤ i → let F := blockLabel L N B f K
      s*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))-A ≤
        (N:ℝ)*(regularizedProfile L F N B K p (blockDepth N B k)-
          regularizedProfile L F N B K p (blockDepth N B i)))
    (hpoint : (max 1 ((49*(((2:ℝ)^(i+j)*(2:ℝ)^A)*((2:ℝ)^B)^s)*4^s)*
      (W*(2:ℝ)^(2*i+2*j))))*4^s ≤ E) :
    ProfileEndpointBound N B K L f p Q i j s W
      ((1/(2:ℝ)^(blockDepth N B j-blockDepth N B i+2))^(-s)/(640*E^3*((N:ℝ)+3))) := by
  have hh := profileEndpointBound_normal hN hL f p Q hQ hji hi hs hA hW hprofile
  let D := blockDepth N B j-blockDepth N B i+2
  let C := (49*(((2:ℝ)^(i+j)*(2:ℝ)^A)*((2:ℝ)^B)^s)*4^s)*(W*(2:ℝ)^(2*i+2*j))
  let H := max 1 (max W ((max 1 C)*4^s))
  have hH : 1 ≤ H := le_max_left _ _
  have hHE : H ≤ E := max_le hE (max_le hWE hpoint)
  have hD : D ≤ N+2 := by dsimp [D,blockDepth]; omega
  have hcost := planar_normal_cost_bound hs1 hD hH hW hE hHE hWE
  have hcrit : 0 ≤ planarCriticalConstant D s := by unfold planarCriticalConstant; positivity
  have hcost0 : 0 < W*H*80^s*(1+H*planarCriticalConstant D s) := by positivity
  exact hh.mono_value (div_le_div_of_nonneg_left (by positivity) hcost0 hcost)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem profile_geometry_costs {K i j B : ℕ} (hi : i ≤ K) (hj : j ≤ K)
    {t A W : ℝ} (_ht : 0 ≤ t) (ht2 : t ≤ 2) (hA : 0 ≤ A) (hW : 1 ≤ W) :
    (max 1 ((49*(((2:ℝ)^(i+j)*(2:ℝ)^A)*((2:ℝ)^B)^t)*4^t)*
      (W*(2:ℝ)^(2*i+2*j))))*4^t ≤
        100000*W*(2:ℝ)^(6*K)*(2:ℝ)^A*(2:ℝ)^(2*B) ∧
    25*(49*((2:ℝ)^i*(2:ℝ)^(t*((B:ℝ)+3)+A))) ≤
        100000*W*(2:ℝ)^(6*K)*(2:ℝ)^A*(2:ℝ)^(2*B) := by
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have h4 : (4:ℝ)^t ≤ 16 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) ht2
    norm_num only [Real.rpow_two] at hh
    exact hh
  have hB : ((2:ℝ)^B)^t ≤ (2:ℝ)^(2*B) := by
    have hh := Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ (2:ℝ)^B from one_le_pow₀ (by norm_num)) ht2
    simpa only [Real.rpow_two,← pow_mul,Nat.mul_comm] using hh
  let D := W*(2:ℝ)^(6*K)*(2:ℝ)^A*(2:ℝ)^(2*B)
  have hD : 1 ≤ D := by
    apply one_le_mul_of_one_le_of_one_le
    · apply one_le_mul_of_one_le_of_one_le
      · exact one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ (by norm_num))
      · exact Real.one_le_rpow (by norm_num) hA
    · exact one_le_pow₀ (by norm_num)
  have hC : (49*(((2:ℝ)^(i+j)*(2:ℝ)^A)*((2:ℝ)^B)^t)*4^t)*
      (W*(2:ℝ)^(2*i+2*j)) ≤ 784*D := by
    have hp : (2:ℝ)^((i+j)+(2*i+2*j)) ≤ (2:ℝ)^(6*K) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      _ ≤ (49*(((2:ℝ)^(i+j)*(2:ℝ)^A)*(2:ℝ)^(2*B))*16)*
          (W*(2:ℝ)^(2*i+2*j)) := by gcongr
      _ = 784*W*(2:ℝ)^((i+j)+(2*i+2*j))*(2:ℝ)^A*(2:ℝ)^(2*B) := by rw [pow_add]; ring
      _ ≤ 784*W*(2:ℝ)^(6*K)*(2:ℝ)^A*(2:ℝ)^(2*B) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)) (by positivity)
      _ = _ := by dsimp [D]; ring
  have hmax : max 1 ((49*(((2:ℝ)^(i+j)*(2:ℝ)^A)*((2:ℝ)^B)^t)*4^t)*
      (W*(2:ℝ)^(2*i+2*j))) ≤ 784*D := max_le (by linarith only [hD]) hC
  constructor
  · calc
      _ ≤ (784*D)*16 := mul_le_mul hmax h4 (Real.rpow_nonneg (by norm_num) _) (by linarith only [hD])
      _ ≤ 100000*D := by nlinarith only [hD]
      _ = _ := by dsimp [D]; ring
  · have hexp : t*((B:ℝ)+3)+A ≤ (2*B:ℕ)+6+A := by
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_right ht2 (show 0 ≤ (B:ℝ)+3 by positivity)]
    calc
      _ ≤ 25*(49*((2:ℝ)^i*(2:ℝ)^(((2*B:ℕ):ℝ)+6+A))) := by gcongr; norm_num
      _ = 78400*(2:ℝ)^i*(2:ℝ)^A*(2:ℝ)^(2*B) := by
        rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),
          Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_natCast]
        norm_num
        ring
      _ ≤ 100000*W*(2:ℝ)^(6*K)*(2:ℝ)^A*(2:ℝ)^(2*B) := by
        have hp : (2:ℝ)^i ≤ (2:ℝ)^(6*K) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hh : (78400:ℝ) ≤ 100000*W := by linarith only [hW]
        gcongr
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem profile_normal_power_cost {N : ℕ} {q r A : ℝ}
    (hpoly : 640*((N:ℝ)+3) ≤ (2:ℝ)^(r*(N:ℝ))) :
    640*((2:ℝ)^(q*(N:ℝ)+A))^3*((N:ℝ)+3) ≤
      (2:ℝ)^((3*q+r)*(N:ℝ)+3*A) := by
  calc
    _ = (640*((N:ℝ)+3))*((2:ℝ)^(q*(N:ℝ)+A))^3 := by ring
    _ ≤ (2:ℝ)^(r*(N:ℝ))*((2:ℝ)^(q*(N:ℝ)+A))^3 :=
      mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      norm_num
      ring
theorem dyadic_power_below_normal_factor (D : ℕ) {s loss C : ℝ} (hC : 0 < C)
    (hcost : C ≤ (2:ℝ)^loss) :
    (2:ℝ)^(s*(D:ℝ)-loss) ≤ (1/(2:ℝ)^D)^(-s)/C := by
  rw [dyadic_inverse_power_eq,neg_neg,Real.rpow_sub (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_left (by positivity) hC hcost
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
theorem profileGeometryConstant_ge {W A : ℝ} (hW : 1 ≤ W) (hA : 0 ≤ A) (K B : ℕ) :
    W ≤ profileGeometryConstant K B W A := by
  have h1 : W ≤ 100000*W := by nlinarith only [hW]
  have h2 : 100000*W ≤ 100000*W*(2:ℝ)^(6*K) :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have h3 : 100000*W*(2:ℝ)^(6*K) ≤ 100000*W*(2:ℝ)^(6*K)*(2:ℝ)^A :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) hA)
  exact h1.trans (h2.trans (h3.trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by norm_num)))))
theorem block_cell_normal_gain {N B K : ℕ} (hN : 0 < N)
    {L : Finset (CellPath 2)} (hL : L ⊆ cubePaths 2 N)
    (f : CellPath 2 → List ℕ) (p : CellPath 2) (Q : DyadicCube 2) (hQ : Q.side = 1)
    {i j : ℕ} (hji : j ≤ i) (hi : i ≤ K) {s θ W : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hθ : 0 ≤ θ) (hW : 1 ≤ W)
    (hslope : let g := regularizedProfile L (blockLabel L N B f K) N B K p
      s ≤ intervalSecantSlope (fun x => g ((N:ℝ)*x))
        (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2)
    (herr : let g := regularizedProfile L (blockLabel L N B f K) N B K p
      ∀ x ∈ Icc (blockProfileCell N B (i,j)).1
          ((blockProfileCell N B (i,j)).1+(blockProfileCell N B (i,j)).2),
        -θ*(blockProfileCell N B (i,j)).2 ≤ intervalSecantError (fun u => g ((N:ℝ)*u))
          (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2 x) :
    let A := θ*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))
    let E := profileGeometryConstant K B W A
    ProfileEndpointBound N B K L f p Q i j s W
      ((1/(2:ℝ)^(blockDepth N B j-blockDepth N B i+2))^(-s)/(640*E^3*((N:ℝ)+3))) := by
  let A := θ*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))
  have hA : 0 ≤ A := mul_nonneg hθ (sub_nonneg.mpr (Nat.cast_le.mpr (blockDepth_antitone N B hji)))
  have hWE := profileGeometryConstant_ge hW hA K B
  have hpoint := (profile_geometry_costs (B := B) hi (hji.trans hi) hs
    (hs1.trans (by norm_num)) hA hW).1
  have hprofile := blockProfileCell_chord_lower (B := B) (i := i) (j := j)
    (regularizedProfile L (blockLabel L N B f K) N B K p) hN hslope herr
  exact profileEndpointBound_normal_budget hN hL f p Q hQ hji hi hs hs1 hA hW
    (hW.trans hWE) hWE hprofile hpoint
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
theorem block_cell_normal_power {N B K : ℕ} (hN : 0 < N)
    {L : Finset (CellPath 2)} (hL : L ⊆ cubePaths 2 N)
    (f : CellPath 2 → List ℕ) (p : CellPath 2) (Q : DyadicCube 2) (hQ : Q.side = 1)
    {i j : ℕ} (hji : j ≤ i) (hi : i ≤ K) {s θ W q r : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hθ : 0 ≤ θ) (hW : 1 ≤ W)
    (hslope : let g := regularizedProfile L (blockLabel L N B f K) N B K p
      s ≤ intervalSecantSlope (fun x => g ((N:ℝ)*x))
        (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2)
    (herr : let g := regularizedProfile L (blockLabel L N B f K) N B K p
      ∀ x ∈ Icc (blockProfileCell N B (i,j)).1
          ((blockProfileCell N B (i,j)).1+(blockProfileCell N B (i,j)).2),
        -θ*(blockProfileCell N B (i,j)).2 ≤ intervalSecantError (fun u => g ((N:ℝ)*u))
          (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2 x)
    (hgeometry : profileGeometryConstant K B W (θ*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))) ≤
      (2:ℝ)^(q*(N:ℝ)+θ*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))))
    (hpoly : 640*((N:ℝ)+3) ≤ (2:ℝ)^(r*(N:ℝ))) :
    ProfileEndpointBound N B K L f p Q i j s W
      ((2:ℝ)^((s-3*θ)*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))-(3*q+r)*(N:ℝ))) := by
  let d := (blockDepth N B j:ℝ)-(blockDepth N B i:ℝ)
  let A := θ*d
  let E := profileGeometryConstant K B W A
  let loss := (3*q+r)*(N:ℝ)+3*A
  have hE0 : 0 < E := by dsimp [E,profileGeometryConstant]; positivity
  have hcost : 640*E^3*((N:ℝ)+3) ≤ (2:ℝ)^loss := by
    calc
      _ ≤ 640*((2:ℝ)^(q*(N:ℝ)+A))^3*((N:ℝ)+3) := by gcongr
      _ ≤ _ := profile_normal_power_cost hpoly
  have hcost0 : 0 < 640*E^3*((N:ℝ)+3) := by positivity
  have hbound := block_cell_normal_gain hN hL f p Q hQ hji hi hs hs1 hθ hW hslope herr
  apply hbound.mono_value
  have hdepth : ((blockDepth N B j-blockDepth N B i+2:ℕ):ℝ) = d+2 := by
    rw [Nat.cast_add,Nat.cast_sub (blockDepth_antitone N B hji)]
    norm_num
    rfl
  calc
    _ ≤ (2:ℝ)^(s*((blockDepth N B j-blockDepth N B i+2:ℕ):ℝ)-loss) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [hdepth]
      dsimp [loss,A,d]
      nlinarith only [hs]
    _ ≤ (1/(2:ℝ)^(blockDepth N B j-blockDepth N B i+2))^(-s)/(640*E^3*((N:ℝ)+3)) :=
      dyadic_power_below_normal_factor _ hcost0 hcost
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
theorem profileEndpointBound_good {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) :
    ∃ ε η : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < η ∧ 0 < N0 ∧
    ∀ n : ℕ, N0 ≤ n+3 → ∀ s t W : ℝ,
      κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 → 1 ≤ W →
    ∀ N B K : ℕ, 0 < N → ∀ L : Finset (CellPath 2), L ⊆ cubePaths 2 N →
    ∀ (f : CellPath 2 → List ℕ) (p : CellPath 2) (Q : DyadicCube 2), Q.side = 1 →
    ∀ i j : ℕ, j ≤ i → i ≤ K → blockDepth N B j-blockDepth N B i = 2*n →
    ∀ A : ℝ, 0 ≤ A →
      (∀ k, j ≤ k → k ≤ i → let F := blockLabel L N B f K
        let v := (N:ℝ)*(regularizedProfile L F N B K p (blockDepth N B k)-
          regularizedProfile L F N B K p (blockDepth N B i))
        t*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))-A ≤ v ∧
          v ≤ t*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))+A) →
      let E := Real.exp (ε*((n+3:ℕ):ℝ)*Real.log 2)
      (max 1 ((49*(((2:ℝ)^(i+j)*(2:ℝ)^A)*((2:ℝ)^B)^t)*4^t)*
        (W*(2:ℝ)^(2*i+2*j))))*4^t ≤ E →
      25*(49*((2:ℝ)^i*(2:ℝ)^(t*((B:ℝ)+3)+A))) ≤ E → W ≤ E →
      ProfileEndpointBound N B K L f p Q i j s W ((1/(2:ℝ)^(2*n+2))^(-(s+η))) := by
  obtain ⟨ε,η,N0,hε,hε1,hη,hN0,hgain⟩ := blockClass_parent_quarter_good_gain hκ hκ1
  refine ⟨ε,η,N0,hε,hε1,hη,hN0,?_⟩
  intro n hn s t W hs hs1 hgap ht hW N B K hN L hL f p Q hQ i j hji hi hlen A hA hprofile
  dsimp only
  intro hpoint hcover hWE L' g q a₀ r₀ hL' C S hsub hmass ha₀ p₀ hp₀ m hm V Z hV
  have hbad := hgain n hn s t m hs hs1 hgap ht hm N a₀ hN L L' hL hL'
    B f g K p q r₀ hsub W (zero_le_one.trans hW) hmass Q hQ i j hji hi ha₀ p₀ hp₀ hlen
    A hA hprofile hpoint hcover V (by
      intro x hx
      obtain ⟨hlo,hhi,hch,hsp,hb,hinc⟩ := hV x hx
      rw [hlen] at hsp hb hinc
      exact ⟨hlo,hhi.trans (mul_le_mul_of_nonneg_right hWE hm.le),hch,hsp,
        normalizedFiniteBallBound_mono_constant (by positivity) hWE hb,
        fun l hl => (hinc l hl).2⟩)
  have hh := (lt_of_not_ge hbad).le
  apply (le_div_iff₀ hm).2
  rw [Real.rpow_neg (by positivity : 0 ≤ 1/(2:ℝ)^(2*n+2))]
  simpa only [div_eq_mul_inv,mul_comm] using hh
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
theorem block_cell_good_gain {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) :
    ∃ ε η : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < η ∧ 0 < N0 ∧
    ∀ n : ℕ, N0 ≤ n+3 → ∀ s t W θ : ℝ,
      κ ≤ s → s ≤ 1-8*κ → 2*κ ≤ t-s → t ≤ 2 → 1 ≤ W → 0 ≤ θ →
    ∀ N B K : ℕ, 0 < N → ∀ L : Finset (CellPath 2), L ⊆ cubePaths 2 N →
    ∀ (f : CellPath 2 → List ℕ) (p : CellPath 2) (Q : DyadicCube 2), Q.side = 1 →
    ∀ i j : ℕ, j ≤ i → i ≤ K → blockDepth N B j-blockDepth N B i = 2*n →
      (let g := regularizedProfile L (blockLabel L N B f K) N B K p;
        t = intervalSecantSlope (fun x => g ((N:ℝ)*x))
          (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2) →
      (let g := regularizedProfile L (blockLabel L N B f K) N B K p;
        ∀ x ∈ Icc (blockProfileCell N B (i,j)).1
            ((blockProfileCell N B (i,j)).1+(blockProfileCell N B (i,j)).2),
          |intervalSecantError (fun u => g ((N:ℝ)*u))
            (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2 x| ≤
              θ*(blockProfileCell N B (i,j)).2) →
      profileGeometryConstant K B W (θ*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))) ≤
        Real.exp (ε*((n+3:ℕ):ℝ)*Real.log 2) →
      ProfileEndpointBound N B K L f p Q i j s W ((1/(2:ℝ)^(2*n+2))^(-(s+η))) := by
  obtain ⟨ε,η,N0,hε,hε1,hη,hN0,hgood⟩ := profileEndpointBound_good hκ hκ1
  refine ⟨ε,η,N0,hε,hε1,hη,hN0,?_⟩
  intro n hn s t W θ hs hs1 hgap ht hW hθ N B K hN L hL f p Q hQ i j hji hi hlen
    hslope herr hbudget
  let A := θ*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))
  have hA : 0 ≤ A := mul_nonneg hθ (sub_nonneg.mpr (Nat.cast_le.mpr (blockDepth_antitone N B hji)))
  have ht0 : 0 ≤ t := by linarith only [hκ,hs,hgap]
  obtain ⟨hpoint,hcover⟩ := profile_geometry_costs (B := B) hi (hji.trans hi) ht0 ht hA hW
  have hlo := blockProfileCell_chord_lower (B := B) (i := i) (j := j) (ε := θ)
    (regularizedProfile L (blockLabel L N B f K) N B K p) hN hslope.le
    (fun x hx => by simpa only [neg_mul] using (abs_le.mp (herr x hx)).1)
  have hhi := blockProfileCell_chord_upper (B := B) (i := i) (j := j) (ε := θ)
    (regularizedProfile L (blockLabel L N B f K) N B K p) hN hslope.symm.le
    (fun x hx => (abs_le.mp (herr x hx)).2)
  have hprofile := fun k hjk hki => And.intro (hlo k hjk hki) (hhi k hjk hki)
  exact hgood n hn s t W hs hs1 hgap ht hW N B K hN L hL f p Q hQ i j hji hi hlen A hA
    hprofile (hpoint.trans hbudget) (hcover.trans hbudget)
    ((profileGeometryConstant_ge hW hA K B).trans hbudget)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
theorem blockProfileCell_gain_exponent {N B i j : ℕ} (hN : 0 < N)
    (g : ℝ → ℝ) (u s η θ loss : ℝ) :
    profileGainExponent g u s η (3*θ) loss N (blockProfileCell N B (i,j)) =
      (s-3*θ)*( (blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))+
        (if u ≤ intervalSecantSlope g (blockProfileCell N B (i,j)).1
          (blockProfileCell N B (i,j)).2
          then η*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ)) else 0)-loss*N := by
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold profileGainExponent
  split_ifs
  all_goals dsimp [blockProfileCell]
  all_goals field_simp
  all_goals ring
theorem dyadic_good_power_weaken {N D n : ℕ} {s η θ loss : ℝ}
    (hs : 0 ≤ s) (hη : 0 ≤ η) (hθ : 0 ≤ θ) (hloss : 0 ≤ loss)
    (hD : D = 2*n) :
    (2:ℝ)^((s+η-3*θ)*(D:ℝ)-loss*N) ≤ (1/(2:ℝ)^(2*n+2))^(-(s+η)) := by
  rw [dyadic_inverse_power_eq,neg_neg]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have ht : 0 ≤ 3*θ*(D:ℝ) := by positivity
  have hl : 0 ≤ loss*(N:ℝ) := by positivity
  rw [hD] at ht ⊢
  push_cast
  push_cast at ht
  nlinarith only [ht,hl,hs,hη]
theorem block_cell_power {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) :
    ∃ ε η : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < η ∧ 0 < N0 ∧
    ∀ n : ℕ, N0 ≤ n+3 → ∀ s W θ q r : ℝ,
      κ ≤ s → s ≤ 1-8*κ → 1 ≤ W → 0 ≤ θ → 0 ≤ 3*q+r →
    ∀ N B K : ℕ, 0 < N → ∀ L : Finset (CellPath 2), L ⊆ cubePaths 2 N →
    ∀ (f : CellPath 2 → List ℕ) (p : CellPath 2) (Q : DyadicCube 2), Q.side = 1 →
    ∀ i j : ℕ, j ≤ i → i ≤ K → blockDepth N B j-blockDepth N B i = 2*n →
      (let g := fun x => regularizedProfile L (blockLabel L N B f K) N B K p ((N:ℝ)*x);
        s ≤ intervalSecantSlope g (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2 ∧
        intervalSecantSlope g (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2 ≤ 2 ∧
        (∀ x ∈ Icc (blockProfileCell N B (i,j)).1
            ((blockProfileCell N B (i,j)).1+(blockProfileCell N B (i,j)).2),
          -θ*(blockProfileCell N B (i,j)).2 ≤ intervalSecantError g
            (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2 x) ∧
        (s+2*κ ≤ intervalSecantSlope g (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2 →
          ∀ x ∈ Icc (blockProfileCell N B (i,j)).1
              ((blockProfileCell N B (i,j)).1+(blockProfileCell N B (i,j)).2),
            |intervalSecantError g (blockProfileCell N B (i,j)).1
              (blockProfileCell N B (i,j)).2 x| ≤ θ*(blockProfileCell N B (i,j)).2)) →
      profileGeometryConstant K B W (θ*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))) ≤
        (2:ℝ)^(q*(N:ℝ)+θ*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))) →
      q*(N:ℝ)+θ*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ)) ≤ ε*((n+3:ℕ):ℝ) →
      640*((N:ℝ)+3) ≤ (2:ℝ)^(r*(N:ℝ)) →
      ProfileEndpointBound N B K L f p Q i j s W
        ((2:ℝ)^(profileGainExponent
          (fun x => regularizedProfile L (blockLabel L N B f K) N B K p ((N:ℝ)*x))
          (s+2*κ) s η (3*θ) (3*q+r) N (blockProfileCell N B (i,j)))) := by
  obtain ⟨ε,η,N0,hε,hε1,hη,hN0,hgood⟩ := block_cell_good_gain hκ hκ1
  refine ⟨ε,η,N0,hε,hε1,hη,hN0,?_⟩
  intro n hn s W θ q r hs hs1 hW hθ hloss N B K hN L hL f p Q hQ i j hji hi hlen
    hprofile hgeometry hscale hpoly
  obtain ⟨hslope,ht,hlo,hlinear⟩ := hprofile
  let g := fun x => regularizedProfile L (blockLabel L N B f K) N B K p ((N:ℝ)*x)
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hs1' : s ≤ 1 := by linarith
  have hcast : ((blockDepth N B j-blockDepth N B i:ℕ):ℝ) =
      (blockDepth N B j:ℝ)-(blockDepth N B i:ℝ) :=
    Nat.cast_sub (blockDepth_antitone N B hji)
  rw [blockProfileCell_gain_exponent hN]
  by_cases hh : s+2*κ ≤ intervalSecantSlope g (blockProfileCell N B (i,j)).1 (blockProfileCell N B (i,j)).2
  · rw [if_pos hh]
    have hbudget : profileGeometryConstant K B W (θ*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))) ≤
        Real.exp (ε*((n+3:ℕ):ℝ)*Real.log 2) := by
      calc
        _ ≤ (2:ℝ)^(q*(N:ℝ)+θ*((blockDepth N B j:ℝ)-(blockDepth N B i:ℝ))) := hgeometry
        _ ≤ (2:ℝ)^(ε*((n+3:ℕ):ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hscale
        _ = _ := by rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]; congr 1; ring
    have hb := hgood n hn s (intervalSecantSlope g (blockProfileCell N B (i,j)).1
      (blockProfileCell N B (i,j)).2) W θ hs hs1 (by linarith only [hh]) ht hW hθ
      N B K hN L hL f p Q hQ i j hji hi hlen rfl (hlinear hh) hbudget
    apply hb.mono_value
    convert dyadic_good_power_weaken (N := N) hs0 hη.le hθ hloss hlen using 1
    rw [hcast]
    congr 1
    ring
  · rw [if_neg hh,add_zero]
    exact block_cell_normal_power hN hL f p Q hQ hji hi hs0 hs1' hθ hW hslope hlo hgeometry hpoly
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem profile_label_le_first_iterate {H W : ℝ} (hH : 1 ≤ H) (hW : 1 ≤ W)
    (B K : ℕ) :
    (2:ℝ)^(3*K)*((2*B+1:ℕ):ℝ)^K ≤
      profileBudgetSequence H ((2:ℝ)^(3*K)*((2*B+1:ℕ):ℝ)^K) W 1 := by
  rw [profileBudgetSequence]
  change _ ≤ 1024*W^2*H^3*((2:ℝ)^(3*K)*((2*B+1:ℕ):ℝ)^K)
  apply le_mul_of_one_le_left (by positivity)
  have hw : (1:ℝ) ≤ W^2 := one_le_pow₀ hW
  have hh : (1:ℝ) ≤ H^3 := one_le_pow₀ hH
  nlinarith only [mul_le_mul hw hh (by norm_num) (sq_nonneg W)]
theorem profile_sixth_power_le_label_square (B K : ℕ) :
    (2:ℝ)^(6*K) ≤ ((2:ℝ)^(3*K)*((2*B+1:ℕ):ℝ)^K)^2 := by
  have hb : (1:ℝ) ≤ ((2*B+1:ℕ):ℝ)^K := by
    apply one_le_pow₀
    exact_mod_cast (show 1 ≤ 2*B+1 by omega)
  have hh := le_mul_of_one_le_right (show 0 ≤ (2:ℝ)^(3*K) by positivity) hb
  have hpow := pow_le_pow_left₀ (show 0 ≤ (2:ℝ)^(3*K) by positivity) hh 2
  convert hpow using 1
  · rfl
  · rw [← pow_mul]; congr 1; omega
theorem exists_profile_application_budget {ε : ℝ} (hε : 0 < ε) (J : ℕ) :
    ∃ B : ℕ, 0 < B ∧ Even B ∧ ∃ lam : ℝ, 0 < lam ∧ ∃ N0 : ℕ, 0 < N0 ∧
    ∀ m : ℕ, 0 < m → N0 ≤ B*m →
      let N := B*m
      let H : ℝ := (4*(N+2)+11:ℕ)
      let G := (2:ℝ)^(3*(m+1))*((2*B+1:ℕ):ℝ)^(m+1)
      let W := profileBudgetSequence H G ((2:ℝ)^(lam*(N:ℝ)))
      (∀ j ≤ 2*J+1, W j ≤ (2:ℝ)^(ε*(N:ℝ))) ∧
      (∀ j ≤ 2*J, ∀ A : ℝ,
        profileGeometryConstant (m+1) B (W j) A ≤ (2:ℝ)^((4*ε)*(N:ℝ)+A)) ∧
      640*((N:ℝ)+3) ≤ (2:ℝ)^(ε*(N:ℝ)) ∧
      (43264*H^4)^(2*J) ≤ (2:ℝ)^(ε*(N:ℝ)) ∧
      G ≤ (2:ℝ)^((lam/4)*(N:ℝ)) := by
  obtain ⟨B,hB,hBeven,lam,hlam,N1,hN1,hiter⟩ := exists_uniform_profile_iteration_budget hε (2*J+1)
  obtain ⟨N2,hN2,hfixed⟩ := dyadic_polynomial_loss hε
    (show 0 ≤ 100000*(2:ℝ)^(2*B) by positivity) 0
  obtain ⟨N3,hN3,hpoly⟩ := dyadic_polynomial_loss hε (show 0 ≤ (1920:ℝ) by norm_num) 1
  obtain ⟨N4,hN4,hcomp⟩ := dyadic_polynomial_loss hε
    (show 0 ≤ ((43264:ℝ)*19^4)^(2*J) by positivity) (8*J)
  refine ⟨B,hB,hBeven,lam,hlam,max N1 (max N2 (max N3 N4)),by omega,?_⟩
  intro m hm hN
  dsimp only
  let N := B*m
  let H : ℝ := (4*(N+2)+11:ℕ)
  let G := (2:ℝ)^(3*(m+1))*((2*B+1:ℕ):ℝ)^(m+1)
  let W := profileBudgetSequence H G ((2:ℝ)^(lam*(N:ℝ)))
  have h1 : N1 ≤ N := by dsimp [N]; omega
  have h2 : N2 ≤ N := by dsimp [N]; omega
  have h3 : N3 ≤ N := by dsimp [N]; omega
  have h4 : N4 ≤ N := by dsimp [N]; omega
  have exp_eq (a : ℝ) : Real.exp (a*(N:ℝ)*Real.log 2) = (2:ℝ)^(a*(N:ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  have hW (j : ℕ) (hj : j ≤ 2*J+1) : W j ≤ (2:ℝ)^(ε*(N:ℝ)) := (hiter m hm h1 j hj).1
  have hH : 1 ≤ H := by dsimp [H]; exact_mod_cast (show 1 ≤ 4*(N+2)+11 by omega)
  have hW0 : 1 ≤ (2:ℝ)^(lam*(N:ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
  have hG : G ≤ (2:ℝ)^(ε*(N:ℝ)) :=
    (profile_label_le_first_iterate hH hW0 B (m+1)).trans (hW 1 (by omega))
  have hK : (2:ℝ)^(6*(m+1)) ≤ (2:ℝ)^((2*ε)*(N:ℝ)) := by
    calc
      _ ≤ G^2 := profile_sixth_power_le_label_square B (m+1)
      _ ≤ ((2:ℝ)^(ε*(N:ℝ)))^2 := pow_le_pow_left₀ (by positivity) hG 2
      _ = _ := by
        rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
        congr 1
        norm_num
        ring
  have hfixed' : 100000*(2:ℝ)^(2*B) ≤ (2:ℝ)^(ε*(N:ℝ)) := by
    simpa only [pow_zero,mul_one,exp_eq] using hfixed N h2
  refine ⟨hW,?_,?_,?_,(hiter m hm h1 0 (by omega)).2⟩
  · intro j hj A
    have hWj := hW j (show j ≤ 2*J+1 by omega)
    have hWj0 : 0 ≤ W j := zero_le_one.trans
      (profileBudgetSequence_one_le hH (profile_label_cost_one_le B (m+1)) hW0 j)
    calc
      _ = (100000*(2:ℝ)^(2*B))*(W j)*(2:ℝ)^(6*(m+1))*(2:ℝ)^A := by
        dsimp [profileGeometryConstant]
        ring
      _ ≤ (2:ℝ)^(ε*(N:ℝ))*(2:ℝ)^(ε*(N:ℝ))*(2:ℝ)^((2*ε)*(N:ℝ))*(2:ℝ)^A := by
        gcongr
      _ = _ := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
        congr 1
        ring
  · calc
      _ ≤ 1920*((N:ℝ)+1)^1 := by
        change 640*((N:ℝ)+3) ≤ 1920*((N:ℝ)+1)^1
        rw [pow_one]
        nlinarith only [Nat.cast_nonneg (α := ℝ) N]
      _ ≤ Real.exp (ε*(N:ℝ)*Real.log 2) := hpoly N h3
      _ = _ := exp_eq ε
  · have hHle : H ≤ 19*((N:ℝ)+1) := by
      dsimp [H]
      push_cast
      nlinarith only [Nat.cast_nonneg (α := ℝ) N]
    calc
      _ ≤ (43264*(19*((N:ℝ)+1))^4)^(2*J) := by gcongr
      _ = ((43264:ℝ)*19^4)^(2*J)*((N:ℝ)+1)^(8*J) := by
        simp only [mul_pow,← pow_mul]
        rw [show 4*(2*J) = 8*J by omega]
        ring
      _ ≤ Real.exp (ε*(N:ℝ)*Real.log 2) := hcomp N h4
      _ = _ := exp_eq ε
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
theorem profileHighLength_nonneg {f : ℝ → ℝ} (u : ℝ) {S : List (ℝ × ℝ)}
    (hS : ∀ c ∈ S, 0 ≤ c.2) : 0 ≤ profileHighLength f u S := by
  rw [profileHighLength_eq_sum]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
  split_ifs
  · exact hS c hc
  · rfl
theorem profileHighLength_antitone {f : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    {S : List (ℝ × ℝ)} (hS : ∀ c ∈ S, 0 ≤ c.2) :
    profileHighLength f v S ≤ profileHighLength f u S := by
  rw [profileHighLength_eq_sum,profileHighLength_eq_sum]
  induction S with
  | nil => simp
  | cons c S ih =>
    have ht := ih (fun d hd => hS d (by simp [hd]))
    have hc := hS c (by simp)
    simp only [List.map_cons,List.sum_cons]
    have hh : (if v ≤ intervalSecantSlope f c.1 c.2 then c.2 else 0) ≤
        if u ≤ intervalSecantSlope f c.1 c.2 then c.2 else 0 := by
      by_cases hv : v ≤ intervalSecantSlope f c.1 c.2
      · simp only [if_pos hv,if_pos (huv.trans hv),le_refl]
      · rw [if_neg hv]
        split_ifs <;> linarith
    linarith
theorem rounded_profile_gain_cells {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {m : ℕ} (hm : 0 < m) {τ ε s κ : ℝ} (hτ : 0 < τ) (hε : 0 ≤ ε) (hκ : 0 < κ)
    (hmesh : 2/(m:ℝ) ≤ τ/2) (herror : 4/(m:ℝ) ≤ ε*(τ/2))
    (hslack : 16/((m:ℝ)*τ) ≤ κ/2)
    {S : List (ℝ × ℝ)} (hS : StructuredProfilePieces f τ ε (s+κ) 1 S) :
    ∀ c ∈ S.map (innerProfileCell m),
      0 ≤ c.1 ∧ c.1+c.2 ≤ 1 ∧ τ/2 ≤ c.2 ∧
      s ≤ intervalSecantSlope f c.1 c.2 ∧ intervalSecantSlope f c.1 c.2 ≤ 2 ∧
      (∀ x ∈ Icc c.1 (c.1+c.2), -(3*ε)*c.2 ≤ intervalSecantError f c.1 c.2 x) ∧
      (s+2*κ ≤ intervalSecantSlope f c.1 c.2 →
        ∀ x ∈ Icc c.1 (c.1+c.2), |intervalSecantError f c.1 c.2 x| ≤ (3*ε)*c.2) := by
  intro c hc
  obtain ⟨ha,hb,hlen,hslope,halt⟩ :=
    (rounded_structured_profile_pieces hf hm hτ hε hmesh herror hS).2 c hc
  have hpos : 0 < c.2 := (half_pos hτ).trans_le hlen
  refine ⟨ha,hb,hlen,by linarith,?_,?_,?_⟩
  · exact (le_abs_self _).trans (intervalSecantSlope_abs_le hf c.1 hpos)
  · rcases halt with hlin | hsup
    · intro x hx
      simpa only [neg_mul] using (abs_le.mp (hlin x hx)).1
    · exact hsup.2
  · intro hh
    rcases halt with hlin | hsup
    · exact hlin
    · exfalso
      linarith [hsup.1]
theorem rounded_profile_good_length {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {m : ℕ} (hm : 0 < m) {τ ε s κ t χ weak : ℝ}
    (hτ : 0 < τ) (hκ : 0 < κ) (hs : 0 ≤ s)
    (hmesh : 2/(m:ℝ) ≤ τ/2) (hslack : 16/((m:ℝ)*τ) ≤ κ)
    {S : List (ℝ × ℝ)} (hS : StructuredProfilePieces f τ ε (s+κ) 1 S)
    (hf0 : f 0 = 0) (hgrowth : t-weak ≤ f 1)
    (hcover : 1-χ ≤ (S.map Prod.snd).sum)
    (hgap : s+8*κ ≤ t) (hweak : weak+2*χ ≤ κ)
    (hround : (2/(m:ℝ))*(S.length:ℝ) ≤ κ) :
    κ ≤ profileHighLength f (s+2*κ) (S.map (innerProfileCell m)) := by
  have hraw := structured_profile_high_length_lower (κ := χ) (ε := weak) (t := t) hf hτ (by norm_num : (0:ℝ) < 1)
    (show 0 ≤ s+3*κ by positivity) hS hf0 (by simpa only [mul_one] using hgrowth)
    (by simpa only [mul_one,one_mul] using hcover)
  have hnonneg := profileHighLength_nonneg (f := f) (s+3*κ)
    (fun c hc => hτ.le.trans (hS.bounds c hc).2.2)
  have hhigh : 2*κ ≤ profileHighLength f (s+3*κ) S := by
    have hh : 0 ≤ (s+3*κ)*profileHighLength f (s+3*κ) S := mul_nonneg (by positivity) hnonneg
    simp only [mul_one] at hraw
    nlinarith only [hraw,hgap,hweak,hh]
  have hrounded := rounded_profile_high_length_lower hf hm hτ hmesh S
    (fun c hc => (hS.bounds c hc).2.2) (s+3*κ)
  have hmono := profileHighLength_antitone (f := f)
    (show s+2*κ ≤ s+3*κ-16/((m:ℝ)*τ) by linarith)
    (fun c hc => (half_pos hτ).le.trans (innerProfileCells_min_length hm hmesh
      (fun d hd => (hS.bounds d hd).2.2) c hc))
  linarith
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
theorem rounded_profile_endpoint_gain {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) :
    ∃ eg η : ℝ, ∃ Ng : ℕ, 0 < eg ∧ eg ≤ 1 ∧ 0 < η ∧ 0 < Ng ∧
    ∀ m B : ℕ, 0 < m → 0 < B → Even B →
    ∀ L : Finset (CellPath 2), L ⊆ cubePaths 2 (m*B) →
    ∀ (f : CellPath 2 → List ℕ) (p : CellPath 2) (Q : DyadicCube 2), Q.side = 1 →
    ∀ s t α τ β lam χ r ζ : ℝ, κ ≤ s → s ≤ 1-8*κ → 0 ≤ α → 0 < τ → 0 < β → 0 < lam →
    ∀ J : ℕ, ∀ S : List (ℝ × ℝ),
      (let N := m*B;
       let g := fun x => regularizedProfile L (blockLabel L N B f (m+1)) N B (m+1) p ((N:ℝ)*x);
       StructuredProfilePieces g τ α (s+κ) 1 S) →
      (let N := m*B;
       let g := fun x => regularizedProfile L (blockLabel L N B f (m+1)) N B (m+1) p ((N:ℝ)*x);
       t-lam ≤ g 1) →
      1-χ ≤ (S.map Prod.snd).sum → s+8*κ ≤ t → lam+2*χ ≤ κ →
      2/(m:ℝ) ≤ τ/2 → 4/(m:ℝ) ≤ α*(τ/2) → 16/((m:ℝ)*τ) ≤ κ/2 →
      (2/(m:ℝ))*(S.length:ℝ) ≤ r → r ≤ κ → S.length ≤ J →
      4*(Ng:ℝ) ≤ τ*(m*B:ℕ) → 4*β ≤ eg*τ/8 → 3*α ≤ eg/4 →
      s+ζ+β ≤ s*(1-χ-r)+η*κ-9*α-13*β*(J:ℝ) →
      (let N := m*B;
       let H : ℝ := (4*(N+2)+11:ℕ);
       let G := (2:ℝ)^(3*(m+1))*((2*B+1:ℕ):ℝ)^(m+1);
       let W := profileBudgetSequence H G ((2:ℝ)^(lam*(N:ℝ)));
       (∀ j ≤ 2*J, ∀ A : ℝ,
         profileGeometryConstant (m+1) B (W j) A ≤ (2:ℝ)^((4*β)*(N:ℝ)+A)) ∧
       640*((N:ℝ)+3) ≤ (2:ℝ)^(β*(N:ℝ)) ∧
       (43264*H^4)^(2*J) ≤ (2:ℝ)^(β*(N:ℝ))) →
      ProfileEndpointBound (m*B) B (m+1) L f p Q m 0 s ((2:ℝ)^(lam*(m*B:ℕ)))
        ((2:ℝ)^((s+ζ)*(m*B:ℕ))) := by
  obtain ⟨eg,η,Ng,heg,heg1,hη,hNg,hcell⟩ := block_cell_power hκ hκ1
  refine ⟨eg,η,Ng,heg,heg1,hη,hNg,?_⟩
  intro m B hm hB hBeven L hL f p Q hQ s t α τ β lam χ r ζ hs hs1 hα hτ hβ hlam J S
    hS hgrowth hcover hgap hweak hmesh herror hslack hround hr hcount hlarge hbeta halpha hgain hbudget
  let N := m*B
  let K := m+1
  let g := fun x => regularizedProfile L (blockLabel L N B f K) N B K p ((N:ℝ)*x)
  let H : ℝ := (4*(N+2)+11:ℕ)
  let G := (2:ℝ)^(3*K)*((2*B+1:ℕ):ℝ)^K
  let W := profileBudgetSequence H G ((2:ℝ)^(lam*(N:ℝ)))
  have hN : 0 < N := Nat.mul_pos hm hB
  have hNR : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hf : LipschitzWith 2 g := planarProfile_lipschitz hN hL _ B K p
  have hg0 : g 0 = 0 := by simp [g,regularizedProfile_zero]
  obtain ⟨hgeom,hpoly,hcost⟩ := hbudget
  have hrounded := rounded_profile_gain_cells hf hm hτ hα hκ hmesh herror hslack hS
  have hhigh : κ ≤ profileHighLength g (s+2*κ) (S.map (innerProfileCell m)) :=
    rounded_profile_good_length hf hm hτ hκ (hκ.le.trans hs) hmesh
      (by linarith only [hslack,hκ]) hS hg0 hgrowth hcover hgap hweak (hround.trans hr)
  have hord := (rounded_structured_profile_pieces hf hm hτ hα hmesh herror hS).1
  obtain ⟨I,hI,_,hordered⟩ := exists_rounded_block_interval_map hm hB S
    (fun c hc => ⟨(hS.bounds c hc).1,(hS.bounds c hc).2.1⟩)
    (fun c hc => (half_pos hτ).trans_le (hrounded _ (List.mem_map.mpr ⟨c,hc,rfl⟩)).2.2.1) hord
  let R := S.map I
  let e := fun c : ℕ × ℕ => profileGainExponent g (s+2*κ) s η (9*α) (13*β) N
    (blockProfileCell N B c)
  have hRlen : R.length = S.length := by simp [R]
  have hH : 1 ≤ H := by dsimp [H]; exact_mod_cast (show 1 ≤ 4*(N+2)+11 by omega)
  have hG : 1 ≤ G := profile_label_cost_one_le B K
  have hW0 : 1 ≤ (2:ℝ)^(lam*(N:ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
  have hW (k : ℕ) : 1 ≤ W k := profileBudgetSequence_one_le hH hG hW0 k
  have hWmono : Monotone W := profileBudgetSequence_monotone hH hG hW0
  have hbase (c : ℕ × ℕ) (hc : c ∈ R) :
      ProfileEndpointBound N B K L f p Q c.1 c.2 s (W (2*R.length)) ((2:ℝ)^(e c)) := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    have hi := hI a ha
    have heq : innerProfileCell m a = blockProfileCell N B (I a) :=
      blockProfileCell_eq_of_endpoints hi.2.2.1 hi.2.2.2
    have hh := hrounded (innerProfileCell m a) (List.mem_map.mpr ⟨a,ha,rfl⟩)
    rw [heq] at hh
    obtain ⟨n,hn⟩ := exists_half_block_length (m := m) (i := (I a).1) (j := (I a).2) hBeven
    have hcast : ((blockDepth N B (I a).2-blockDepth N B (I a).1:ℕ):ℝ) =
        (blockDepth N B (I a).2:ℝ)-(blockDepth N B (I a).1:ℝ) :=
      Nat.cast_sub (blockDepth_antitone N B hi.1.le)
    have hd : τ*(N:ℝ)/2 ≤ (2*n:ℕ) := by
      have hl := hh.2.2.1
      change τ/2 ≤ ((blockDepth N B (I a).2:ℝ)-(blockDepth N B (I a).1:ℝ))/N at hl
      have hl' := (le_div_iff₀ hNR).mp hl
      rw [← hcast,hn] at hl'
      linarith only [hl']
    have hnlarge : Ng ≤ n+3 := by
      have hnn : (Ng:ℝ) ≤ n := by
        push_cast at hd
        nlinarith only [hd,hlarge]
      have : Ng ≤ n := Nat.cast_le.mp hnn
      omega
    have hscale : (4*β)*(N:ℝ)+(3*α)*
        ((blockDepth N B (I a).2:ℝ)-(blockDepth N B (I a).1:ℝ)) ≤ eg*((n+3:ℕ):ℝ) := by
      rw [← hcast,hn]
      have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have h1 := mul_le_mul_of_nonneg_right hbeta hNR.le
      have h2 := mul_le_mul_of_nonneg_left hd heg.le
      have h3 := mul_le_mul_of_nonneg_right halpha (show (0:ℝ) ≤ (2*n:ℕ) by positivity)
      push_cast at h1 h2 h3 ⊢
      nlinarith only [h1,h2,h3,heg]
    have hgeometry := hgeom (2*R.length) (by rw [hRlen]; omega)
      ((3*α)*((blockDepth N B (I a).2:ℝ)-(blockDepth N B (I a).1:ℝ)))
    have hdata : s ≤ intervalSecantSlope g (blockProfileCell N B (I a)).1 (blockProfileCell N B (I a)).2 ∧
        intervalSecantSlope g (blockProfileCell N B (I a)).1 (blockProfileCell N B (I a)).2 ≤ 2 ∧
        (∀ x ∈ Icc (blockProfileCell N B (I a)).1
          ((blockProfileCell N B (I a)).1+(blockProfileCell N B (I a)).2),
          -(3*α)*(blockProfileCell N B (I a)).2 ≤ intervalSecantError g
            (blockProfileCell N B (I a)).1 (blockProfileCell N B (I a)).2 x) ∧
        (s+2*κ ≤ intervalSecantSlope g (blockProfileCell N B (I a)).1 (blockProfileCell N B (I a)).2 →
          ∀ x ∈ Icc (blockProfileCell N B (I a)).1
            ((blockProfileCell N B (I a)).1+(blockProfileCell N B (I a)).2),
            |intervalSecantError g (blockProfileCell N B (I a)).1 (blockProfileCell N B (I a)).2 x| ≤
              (3*α)*(blockProfileCell N B (I a)).2) := hh.2.2.2
    have hb := hcell n hnlarge s (W (2*R.length)) (3*α) (4*β) β hs hs1
      (hW _) (by positivity) (by positivity) N B K hN L hL f p Q hQ (I a).1 (I a).2
      hi.1.le (by dsimp [K]; omega) hn hdata hgeometry hscale hpoly
    convert hb using 1
    dsimp [e,g]
    ring_nf
  have hcover' : 1-χ-r ≤ ((S.map (innerProfileCell m)).map Prod.snd).sum := by
    have hh := innerProfileCells_length_lower hm S
    linarith only [hh,hcover,hround]
  have hlength : ((S.map (innerProfileCell m)).map Prod.snd).sum ≤ 1 := by
    simpa only [sub_zero] using ordered_interval_length_le (by norm_num : (0:ℝ) ≤ 1) hord
      (fun c hc => ⟨(hrounded c hc).1,(hrounded c hc).2.1,
        (half_pos hτ).le.trans (hrounded c hc).2.2.1⟩)
  have hsum : ((s+ζ)+β)*(N:ℝ) ≤ (R.map e).sum := by
    have hh := profile_gain_exponent_lower (S.map (innerProfileCell m)) g
      hNR.le (hκ.le.trans hs) hη.le (by positivity : 0 ≤ 9*α) (by positivity : 0 ≤ 13*β)
      (κ := χ+r) (h := κ) (J := J) (target := (s+ζ)+β)
      (by convert hcover' using 1 <;> (first | rfl | ring)) hlength hhigh
      (by simpa only [List.length_map] using (Nat.cast_le.mpr hcount : (S.length:ℝ) ≤ J))
      (by convert hgain using 1 <;> (first | rfl | ring))
    have he := rounded_block_gain_sum S I (fun a ha => ⟨(hI a ha).2.2.1,(hI a ha).2.2.2⟩)
      g (s+2*κ) s η (9*α) (13*β) N
    change ((s+ζ)+β)*(N:ℝ) ≤ ((S.map I).map fun c =>
      profileGainExponent g (s+2*κ) s η (9*α) (13*β) N (blockProfileCell N B c)).sum
    rw [he]
    exact hh
  have hcost' : (43264*H^4)^(2*R.length) ≤ (2:ℝ)^(β*(N:ℝ)) := by
    apply le_trans _ hcost
    apply pow_le_pow_right₀
    · have hh : (1:ℝ) ≤ H^4 := one_le_pow₀ hH
      linarith
    · rw [hRlen]
      omega
  exact profileEndpointBound_ordered_power hL f p Q hQ (hκ.le.trans hs) (by linarith) R m 0 hordered
    (by dsimp [K]; omega) e W hW hWmono (fun _ => rfl) hbase
    (target := (s+ζ)*(N:ℝ)) (loss := β*(N:ℝ)) (by nlinarith only [hsum]) hcost'
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem exists_profile_gain_accuracy {κ η eg : ℝ} (hκ : 0 < κ) (hη : 0 < η) (heg : 0 < eg) :
    ∃ α : ℝ, 0 < α ∧ α ≤ κ/100 ∧ α ≤ η*κ/100 ∧ 6*α ≤ eg/4 := by
  let α := min κ (min (η*κ) eg)/100
  have ha : 0 < α := div_pos (lt_min hκ (lt_min (mul_pos hη hκ) heg)) (by norm_num)
  refine ⟨α,ha,?_,?_,?_⟩
  · exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  · exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  · have hh : α ≤ eg/100 := div_le_div_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    linarith
theorem exists_profile_gain_budget {α κ η eg τ : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hη : 0 < η) (heg : 0 < eg) (hτ : 0 < τ) (J : ℕ) :
    ∃ β : ℝ, 0 < β ∧ β ≤ α*κ ∧ β*(13*(J:ℝ)+1) ≤ η*κ/4 ∧ 4*β ≤ eg*τ/8 := by
  let β := min (α*κ) (min (η*κ/(4*(13*(J:ℝ)+1))) (eg*τ/32))/2
  have hden : 0 < 4*(13*(J:ℝ)+1) := by positivity
  have hp : 0 < min (α*κ) (min (η*κ/(4*(13*(J:ℝ)+1))) (eg*τ/32)) :=
    lt_min (mul_pos hα hκ) (lt_min (div_pos (mul_pos hη hκ) hden) (by positivity))
  have hb : 0 < β := half_pos hp
  have hb1 : β ≤ α*κ := by
    have hh := min_le_left (α*κ) (min (η*κ/(4*(13*(J:ℝ)+1))) (eg*τ/32))
    dsimp [β]
    linarith
  have hb2 : β ≤ η*κ/(4*(13*(J:ℝ)+1)) := by
    have hh := (min_le_right (α*κ) (min (η*κ/(4*(13*(J:ℝ)+1))) (eg*τ/32))).trans (min_le_left _ _)
    dsimp [β]
    linarith
  have hb3 : β ≤ eg*τ/32 := by
    have hh := (min_le_right (α*κ) (min (η*κ/(4*(13*(J:ℝ)+1))) (eg*τ/32))).trans (min_le_right _ _)
    dsimp [β]
    linarith
  refine ⟨β,hb,hb1,?_,by linarith⟩
  have hh := (le_div_iff₀ hden).mp hb2
  nlinarith only [hh]
theorem profile_gain_parameters_close {κ η α β lam s t : ℝ} {J : ℕ}
    (_hκ : 0 < κ) (hκ1 : κ ≤ 1/100) (hα : 0 < α) (hακ : α ≤ κ/100)
    (hαη : α ≤ η*κ/100)
    (hβα : β ≤ α*κ) (hβη : β*(13*(J:ℝ)+1) ≤ η*κ/4)
    (hlam : 0 ≤ lam) (hlamb : lam ≤ β) (hs1 : s ≤ 1)
    (ht : s+8*κ ≤ t) :
    let χ := α^2+α+lam/(t-(s+κ));
    lam+2*χ ≤ κ ∧
      s+(η*κ/2)+β ≤ s*(1-χ-α)+η*κ-18*α-13*β*(J:ℝ) := by
  dsimp only
  have ha1 : α ≤ 1 := by linarith
  have hak : α*κ ≤ α := mul_le_of_le_one_right hα.le (by linarith)
  have hd : 0 < t-(s+κ) := by linarith
  have hdiv : lam/(t-(s+κ)) ≤ α/7 := by
    apply (div_le_iff₀ hd).2
    have hh := mul_le_mul_of_nonneg_left (show 7*κ ≤ t-(s+κ) by linarith) (show 0 ≤ α/7 by positivity)
    nlinarith only [hh,hlamb,hβα]
  have hχ : α^2+α+lam/(t-(s+κ)) ≤ 3*α := by
    have hsquare : α^2 ≤ α := by nlinarith only [hα.le,ha1]
    linarith
  have hχ0 : 0 ≤ α^2+α+lam/(t-(s+κ)) := by positivity
  have hprod : s*(α^2+α+lam/(t-(s+κ))+α) ≤ 4*α := by
    exact (mul_le_mul_of_nonneg_right hs1 (by positivity)).trans (by linarith only [hχ])
  constructor
  · linarith only [hlamb,hβα,hak,hχ,hακ,hα.le]
  · nlinarith only [hprod,hβη,hαη,hα.le]
theorem exists_incidence_profile_grid_threshold {α τ κ : ℝ} (hα : 0 < α) (hτ : 0 < τ) (hκ : 0 < κ)
    (Ng N0 : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, M ≤ m → ∀ B : ℕ, 0 < B →
      N0 ≤ B*m ∧ 2/(m:ℝ) ≤ τ/2 ∧ 4/(m:ℝ) ≤ α*τ ∧
      16/((m:ℝ)*τ) ≤ κ/2 ∧ 2/((m:ℝ)*τ) ≤ α ∧ 4*(Ng:ℝ) ≤ τ*(m*B:ℕ) := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((N0:ℝ)+1+4/τ+4/(α*τ)+32/(κ*τ)+4*(Ng:ℝ)/τ)
  have hterms : 0 ≤ 4/τ ∧ 0 ≤ 4/(α*τ) ∧ 0 ≤ 32/(κ*τ) ∧ 0 ≤ 4*(Ng:ℝ)/τ := by
    exact ⟨by positivity,by positivity,by positivity,by positivity⟩
  have hMpos : 0 < M := by
    have : (0:ℝ) < M := by linarith only [hM,hterms.1,hterms.2.1,hterms.2.2.1,hterms.2.2.2,Nat.cast_nonneg (α := ℝ) N0]
    exact_mod_cast this
  refine ⟨M,hMpos,?_⟩
  intro m hm B hB
  have hm0 : 0 < m := hMpos.trans_le hm
  have hmR : (0:ℝ) < m := Nat.cast_pos.mpr hm0
  have hbound := hM.trans_le (Nat.cast_le.mpr hm)
  have hNm : (N0:ℝ) ≤ m := by linarith only [hbound,hterms.1,hterms.2.1,hterms.2.2.1,hterms.2.2.2]
  have h1 : 4/τ ≤ (m:ℝ) := by linarith only [hbound,hterms.2.1,hterms.2.2.1,hterms.2.2.2,Nat.cast_nonneg (α := ℝ) N0]
  have h2 : 4/(α*τ) ≤ (m:ℝ) := by linarith only [hbound,hterms.1,hterms.2.2.1,hterms.2.2.2,Nat.cast_nonneg (α := ℝ) N0]
  have h3 : 32/(κ*τ) ≤ (m:ℝ) := by linarith only [hbound,hterms.1,hterms.2.1,hterms.2.2.2,Nat.cast_nonneg (α := ℝ) N0]
  have h4 : 4*(Ng:ℝ)/τ ≤ (m:ℝ) := by linarith only [hbound,hterms.1,hterms.2.1,hterms.2.2.1,Nat.cast_nonneg (α := ℝ) N0]
  have hmB : m ≤ m*B := Nat.le_mul_of_pos_right m hB
  have hmBR : (m:ℝ) ≤ (m*B:ℕ) := Nat.cast_le.mpr hmB
  have h1' := (div_le_iff₀ hτ).mp h1
  have h2' := (div_le_iff₀ (mul_pos hα hτ)).mp h2
  have h3' := (div_le_iff₀ (mul_pos hκ hτ)).mp h3
  have h4' := (div_le_iff₀ hτ).mp h4
  refine ⟨(Nat.cast_le.mp hNm).trans (by simpa only [Nat.mul_comm] using hmB),?_,?_,?_,?_,?_⟩
  · apply (div_le_iff₀ hmR).2
    nlinarith only [h1']
  · apply (div_le_iff₀ hmR).2
    nlinarith only [h2']
  · apply (div_le_iff₀ (mul_pos hmR hτ)).2
    nlinarith only [h3']
  · apply (div_le_iff₀ (mul_pos hmR hτ)).2
    nlinarith only [h2']
  · nlinarith only [h4',mul_le_mul_of_nonneg_left hmBR hτ.le]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
theorem finiteRampProfile_affine_on_block (d c : ℕ → ℝ) {K i : ℕ}
    (hd : Antitone d) (hi : i < K) {u : ℝ} (hu : d (i+1) ≤ u ∧ u ≤ d i) :
    finiteRampProfile d c K u = finiteRampProfile d c K (d (i+1))+c i*(u-d (i+1)) := by
  classical
  have hr (j : ℕ) : intervalRamp (d (j+1)) (d j) u-
      intervalRamp (d (j+1)) (d j) (d (i+1)) =
      if j = i then u-d (i+1) else 0 := by
    unfold intervalRamp
    by_cases hj : j = i
    · subst j
      rw [if_pos rfl,min_eq_left hu.2,min_eq_right hu.1,
        min_eq_left (hd (Nat.le_succ i)),min_self]
      ring
    · rw [if_neg hj]
      rcases lt_or_gt_of_ne hj with hj | hj
      · have h1 := hu.2.trans (hd (Nat.succ_le_of_lt hj))
        have h2 := hu.2.trans (hd (Nat.le_of_lt hj))
        have h3 := hd (show j+1 ≤ i+1 by omega)
        have h4 := hd (show j ≤ i+1 by omega)
        rw [min_eq_left h2,min_eq_left h1,min_eq_left h4,min_eq_left h3]
        ring
      · have h1 := (hd (show i+1 ≤ j by omega)).trans hu.1
        have h2 := (hd (show i+1 ≤ j+1 by omega)).trans hu.1
        have h3 := hd (show i+1 ≤ j by omega)
        have h4 := hd (show i+1 ≤ j+1 by omega)
        rw [min_eq_right h1,min_eq_right h2,min_eq_right h3,min_eq_right h4]
        ring
  have he : finiteRampProfile d c K u-finiteRampProfile d c K (d (i+1)) =
      ∑ j ∈ Finset.range K, c j*(intervalRamp (d (j+1)) (d j) u-
        intervalRamp (d (j+1)) (d j) (d (i+1))) := by
    simp only [finiteRampProfile,← Finset.sum_sub_distrib,mul_sub]
  simp_rw [hr] at he
  rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji])
    (fun hni => False.elim (hni (Finset.mem_range.mpr hi)))] at he
  simp only [ite_true] at he
  linarith
theorem exists_profile_block (d : ℕ → ℝ) (_hd : Antitone d) (K : ℕ) {u : ℝ}
    (hu : d K ≤ u ∧ u ≤ d 0) :
    u = d 0 ∨ ∃ i < K, d (i+1) ≤ u ∧ u ≤ d i := by
  induction K with
  | zero => exact Or.inl (le_antisymm hu.2 hu.1)
  | succ K ih =>
    by_cases hlast : u ≤ d K
    · exact Or.inr ⟨K,Nat.lt_succ_self K,hu.1,hlast⟩
    · rcases ih ⟨(le_of_not_ge hlast),hu.2⟩ with he | ⟨i,hi,hui⟩
      · exact Or.inl he
      · exact Or.inr ⟨i,Nat.lt_succ_of_lt hi,hui⟩
theorem finiteRampProfile_lower_between_nodes (d c : ℕ → ℝ) (K : ℕ)
    (hd : Antitone d) {t A u : ℝ}
    (hnodes : ∀ i ≤ K, t*d i-A ≤ finiteRampProfile d c K (d i))
    (hu : d K ≤ u ∧ u ≤ d 0) : t*u-A ≤ finiteRampProfile d c K u := by
  rcases exists_profile_block d hd K hu with rfl | ⟨i,hi,hui⟩
  · exact hnodes 0 (Nat.zero_le _)
  · have hlow := hnodes (i+1) hi
    have hhigh := hnodes i hi.le
    have hf := finiteRampProfile_affine_on_block d c hd hi hui
    by_cases hs : t ≤ c i
    · have hm := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hui.1)
      nlinarith
    · have hf' := finiteRampProfile_affine_on_block d c hd hi
        (show d (i+1) ≤ d i ∧ d i ≤ d i from ⟨hd (Nat.le_succ i),le_rfl⟩)
      have hm := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hs)) (sub_nonneg.mpr hui.2)
      nlinarith
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
variable {d : ℕ}
theorem regularizedProfile_lower_from_ratios {N : ℕ} (hN : 0 < N)
    {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N) (F : CellPath d → List ℕ)
    {B : ℕ} (hB : 0 < B) (p : CellPath d) {t A : ℝ}
    (hbound : ∀ i ≤ N/B+1,
      (blockProduct L F N B i p : ℝ)/(blockProduct L F N B (N/B+1) p : ℝ) ≤
        (2 : ℝ)^(A-t*(blockDepth N B i : ℝ)))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    t*x-A/(N : ℝ) ≤ regularizedProfile L F N B (N/B+1) p ((N : ℝ)*x) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hnodes : ∀ i ≤ N/B+1, (t/(N : ℝ))*(blockDepth N B i : ℝ)-A/(N : ℝ) ≤
      regularizedProfile L F N B (N/B+1) p (blockDepth N B i) := by
    intro i hi
    have hb := regularizedProfile_lower_of_ratio_bound hN hL F hB p hi (hbound i hi)
    rw [show (t/(N : ℝ))*(blockDepth N B i : ℝ)-A/(N : ℝ) =
        (t*(blockDepth N B i : ℝ)-A)/(N : ℝ) by ring]
    apply (div_le_iff₀ hNR).2
    nlinarith
  have hbetween : (blockDepth N B (N/B+1) : ℝ) ≤ (N : ℝ)*x ∧
      (N : ℝ)*x ≤ (blockDepth N B 0 : ℝ) := by
    simp only [blockDepth_terminal N hB,Nat.cast_zero,blockDepth,Nat.zero_mul,Nat.sub_zero]
    constructor
    · exact mul_nonneg hNR.le hx.1
    · nlinarith [mul_le_mul_of_nonneg_left hx.2 hNR.le]
  have hp := finiteRampProfile_lower_between_nodes
    (fun i => (blockDepth N B i : ℝ)) (fun i => blockSlope L F N B i p) (N/B+1)
    (fun _ _ h => Nat.cast_le.mpr (blockDepth_antitone N B h)) hnodes hbetween
  have he : (t/(N : ℝ))*((N : ℝ)*x)-A/(N : ℝ) = t*x-A/(N : ℝ) := by
    field_simp
  change t*x-A/(N : ℝ) ≤ finiteRampProfile _ _ _ _
  rw [← he]
  exact hp
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer
open Set
theorem exists_superlinear_merge_left {f : ℝ → ℝ} (hf : Continuous f)
    {a c b s ε : ℝ} (hac : a < c) (hcb : c < b) (hε : 0 ≤ ε)
    (hab : s*(b-a) < f b-f a)
    (hk : intervalSecantSlope f c (b-c) < s)
    (herr : ∀ x ∈ Icc c b, -ε*(b-c) ≤ intervalSecantError f c (b-c) x) :
    ∃ u ∈ Ioo a c, f b-f u = s*(b-u) ∧
      ∀ x ∈ Icc u b, f u+s*(x-u)-ε*(b-u) ≤ f x := by
  let k := intervalSecantSlope f c (b-c)
  have hbc : b-c ≠ 0 := sub_ne_zero.mpr hcb.ne'
  have hkb : f b-f c = k*(b-c) := by
    dsimp [k,intervalSecantSlope]
    rw [show c+(b-c) = b by ring,div_mul_cancel₀ _ hbc]
  let g : ℝ → ℝ := fun x => f x-s*x-(f b-s*b)
  have hg : Continuous g := (hf.sub (continuous_const.mul continuous_id)).sub continuous_const
  have hga : g a < 0 := by dsimp [g]; nlinarith
  have hgc : 0 < g c := by
    have hm := mul_lt_mul_of_pos_right hk (sub_pos.mpr hcb)
    dsimp [g]
    change k*(b-c) < s*(b-c) at hm
    nlinarith [hkb]
  let Z := Icc a c ∩ {x | g x = 0}
  have hZ : IsCompact Z := isCompact_Icc.inter_right (isClosed_eq hg continuous_const)
  have hZne : Z.Nonempty := by
    obtain ⟨u,hu,hgu⟩ := intermediate_value_Icc hac.le hg.continuousOn ⟨hga.le,hgc.le⟩
    exact ⟨u,hu,hgu⟩
  obtain ⟨u,hu,hmax⟩ := hZ.exists_isGreatest hZne
  have hgu : g u = 0 := hu.2
  have hua : a < u := lt_of_le_of_ne hu.1.1 (by
    intro he
    have hz := hgu
    rw [← he] at hz
    linarith)
  have huc : u < c := lt_of_le_of_ne hu.1.2 (by
    intro he
    have hz := hgu
    rw [he] at hz
    linarith)
  have hleft : ∀ x ∈ Icc u c, 0 ≤ g x := by
    intro x hx
    by_contra hn
    have hneg : g x < 0 := lt_of_not_ge hn
    have hux : u < x := lt_of_le_of_ne hx.1 (by
      intro he
      rw [← he,hgu] at hneg
      linarith)
    obtain ⟨v,hv,hgv⟩ := intermediate_value_Icc hx.2 hg.continuousOn ⟨hneg.le,hgc.le⟩
    have hvZ : v ∈ Z := ⟨⟨hu.1.1.trans (hx.1.trans hv.1),hv.2⟩,hgv⟩
    have hle := hmax hvZ
    linarith [hv.1]
  refine ⟨u,⟨hua,huc⟩,?_,?_⟩
  · have hz := hgu
    dsimp [g] at hz
    linarith
  · intro x hx
    have hz := hgu
    dsimp [g] at hz
    by_cases hxc : x ≤ c
    · have hgx := hleft x ⟨hx.1,hxc⟩
      dsimp [g] at hgx
      have heps := mul_nonneg hε (sub_nonneg.mpr (hx.1.trans hx.2))
      nlinarith
    · have hx' : x ∈ Icc c b := ⟨le_of_not_ge hxc,hx.2⟩
      have he := herr x hx'
      change -ε*(b-c) ≤ f x-f c-k*(x-c) at he
      have hslope := mul_le_mul_of_nonneg_right hk.le (sub_nonneg.mpr hx.2)
      change k*(b-x) ≤ s*(b-x) at hslope
      have herrscale := mul_le_mul_of_nonneg_left (sub_le_sub_left huc.le b) hε
      nlinarith [hkb]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
theorem exists_superlinear_merge_above_cutoff {f : ℝ → ℝ} (hf : Continuous f)
    {c b s t m ε η : ℝ} (hcb : c < b) (hc : 0 < c) (hbm : b ≤ m)
    (hst : s < t) (hη : 0 ≤ η) (hf0 : f 0 = 0)
    (hlower : ∀ x ∈ Icc 0 m, t*x-ε*m ≤ f x)
    (hcut : ε*m/(t-s) < b)
    (hk : intervalSecantSlope f c (b-c) < s)
    (herr : ∀ x ∈ Icc c b, -η*(b-c) ≤ intervalSecantError f c (b-c) x) :
    ∃ u ∈ Ioo 0 c, f b-f u = s*(b-u) ∧ b-c ≤ b-u ∧
      ∀ x ∈ Icc u b, f u+s*(x-u)-η*(b-u) ≤ f x := by
  have hmul := (div_lt_iff₀ (sub_pos.mpr hst)).mp hcut
  have hb := hlower b ⟨(hc.trans hcb).le,hbm⟩
  have hwhole : s*(b-0) < f b-f 0 := by rw [hf0]; nlinarith
  obtain ⟨u,hu,hs,he⟩ := exists_superlinear_merge_left hf hc hcb hη hwhole hk herr
  exact ⟨u,hu,hs,sub_le_sub_left hu.2.le b,he⟩
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
theorem merge_profile_cells {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {H η m ε s t : ℝ} (hH : 0 < H) (hη : 0 < η) (hm : 0 < m)
    (hε : 0 ≤ ε) (hst : s < t) (hf0 : f 0 = 0)
    (hlower : ∀ x ∈ Icc 0 m, t*x-ε*m ≤ f x) :
    ∀ (S : List (ℝ × ℝ)) (b : ℝ), 0 ≤ b → b ≤ m →
      ProfileCellFamily f H (η*H) η m b S →
      ∃ R : List (ℝ × ℝ), StructuredProfilePieces f (η*H) (2*η) s b R ∧
        (S.map Prod.snd).sum-η*H*(S.length : ℝ)-ε*m/(t-s) ≤ (R.map Prod.snd).sum := by
  let r := η*H
  let q := ε*m/(t-s)
  have hr : 0 < r := mul_pos hη hH
  have hq : 0 ≤ q := div_nonneg (mul_nonneg hε hm.le) (sub_pos.mpr hst).le
  suffices hmain : ∀ n : ℕ, ∀ (S : List (ℝ × ℝ)), S.length = n →
      ∀ b : ℝ, 0 ≤ b → b ≤ m → ProfileCellFamily f H r η m b S →
      ∃ R, StructuredProfilePieces f r (2*η) s b R ∧
        (S.map Prod.snd).sum-r*(S.length : ℝ)-q ≤ (R.map Prod.snd).sum by
    intro S b hb hbm hF
    exact hmain S.length S rfl b hb hbm hF
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hn b hb hbm hF
    rcases List.eq_nil_or_concat S with he | ⟨P,c,he⟩
    · subst S
      refine ⟨[],StructuredProfilePieces.nil _ _ _ _ _,?_⟩
      simpa using neg_nonpos.mpr hq
    · rw [he] at hn hF ⊢
      simp only [List.concat_eq_append] at hn hF ⊢
      have hc : c ∈ P++[c] := by simp
      have hcB := hF.bounds c hc
      have hcpos : 0 < c.2 := hr.trans_le hcB.2.2.1
      have hPlt : P.length < n := by
        have hh : P.length+1 = n := by simpa only [List.length_append,List.length_singleton] using hn
        omega
      have hPO := (List.pairwise_append.mp hF.ordered).1
      have hcross : ∀ d ∈ P, d.1+H ≤ c.1 := by
        intro d hd
        exact (List.pairwise_append.mp hF.ordered).2.2 d hd c (by simp)
      have hPF : ProfileCellFamily f H r η m c.1 P := by
        refine ⟨hPO,?_,?_⟩
        · intro d hd
          have hdB := hF.bounds d (by simp [hd])
          exact ⟨hdB.1,hdB.2.1,hdB.2.2.1,hdB.2.2.2.1,
            (add_le_add le_rfl hdB.2.2.2.1).trans (hcross d hd)⟩
        · intro d hd
          exact hF.linear d (by simp [hd])
      have hclin := hF.active_linear hη hH hc
      by_cases hs : s ≤ intervalSecantSlope f c.1 c.2
      · obtain ⟨R,hR,hlen⟩ := ih P.length hPlt P rfl c.1 hcB.1 (by linarith [hcB.2.1]) hPF
        refine ⟨R++[c],hR.append_interval c le_rfl hcB.2.2.2.2 hcB.2.2.1 hcB.1
          (Or.inl ⟨hs,hclin⟩) hcpos.le,?_⟩
        simp only [List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,
          List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
        nlinarith
      · have hslow : intervalSecantSlope f c.1 c.2 < s := lt_of_not_ge hs
        let D := c.1+c.2
        have hD : 0 < D := by dsimp [D]; linarith [hcB.1]
        have hSD : ∀ d ∈ P++[c], d.1+d.2 ≤ D ∧ 0 ≤ d.2 := by
          intro d hd
          have hdB := hF.bounds d hd
          refine ⟨?_,hr.le.trans hdB.2.2.1⟩
          rcases List.mem_append.mp hd with hd | hd
          · have hdc := hcross d hd
            dsimp [D]
            linarith [hdB.2.2.2.1]
          · have hed : d = c := by simpa only [List.mem_singleton] using hd
            subst d
            exact le_rfl
        by_cases hcut : D ≤ q
        · have hsum := ordered_interval_length_le hD.le hF.actual_ordered (by
            intro d hd
            exact ⟨(hF.bounds d hd).1,hSD d hd⟩)
          refine ⟨[],StructuredProfilePieces.nil _ _ _ _ _,?_⟩
          simp only [List.map_nil,List.sum_nil]
          have hrcount : 0 ≤ r*((P++[c]).length : ℝ) := mul_nonneg hr.le (by positivity)
          linarith
        · have hwhole : s*D < f D := by
            have hlow := hlower D ⟨hD.le,hcB.2.2.2.2.trans hbm⟩
            have hqD : ε*m < D*(t-s) := (div_lt_iff₀ (sub_pos.mpr hst)).mp (lt_of_not_ge hcut)
            nlinarith
          have hc0 : 0 < c.1 := by
            by_contra hh
            have he0 : c.1 = 0 := le_antisymm (le_of_not_gt hh) hcB.1
            have hs' := (div_lt_iff₀ hcpos).mp hslow
            change (f (c.1+c.2)-f c.1)/c.2 < s at hslow
            rw [he0,hf0,zero_add] at hs'
            dsimp [D] at hwhole
            rw [he0,zero_add] at hwhole
            linarith
          have hterm : ∀ x ∈ Icc c.1 D,
              -(2*η)*(D-c.1) ≤ intervalSecantError f c.1 (D-c.1) x := by
            intro x hx
            have hh := (abs_le.mp (hclin x hx)).1
            simpa only [D,add_sub_cancel_left,neg_mul] using hh
          have hslow' : intervalSecantSlope f c.1 (D-c.1) < s := by
            simpa only [D,add_sub_cancel_left] using hslow
          obtain ⟨u,hu,hend,hw,huerr⟩ := exists_superlinear_merge_above_cutoff hf.continuous
            (show c.1 < D by dsimp [D]; linarith) hc0
            (hcB.2.2.2.2.trans hbm) hst (by positivity : 0 ≤ 2*η) hf0 hlower
            (lt_of_not_ge hcut) hslow' hterm
          let Q := clipProfilePrefix u r (P++[c])
          have hQF : ProfileCellFamily f H r η m u Q := hF.clip
          have hQlt : Q.length < n := by
            rw [← hn]
            exact clipProfilePrefix_length_lt hr (fun d hd => (hF.bounds d hd).2.2.1)
              ⟨c,hc,hu.2.le⟩
          obtain ⟨R,hR,hlen⟩ := ih Q.length hQlt Q rfl u hu.1.le
            (hu.2.le.trans (by linarith [hcB.2.1])) hQF
          have hdu : 0 < D-u := by dsimp [D]; linarith [hu.2]
          have heSlope : intervalSecantSlope f u (D-u) = s := by
            unfold intervalSecantSlope
            rw [show u+(D-u) = D by ring]
            exact (div_eq_iff hdu.ne').2 hend
          have hpiece : ∀ x ∈ Icc u (u+(D-u)),
              -(2*η)*(D-u) ≤ intervalSecantError f u (D-u) x := by
            intro x hx
            rw [show u+(D-u) = D by ring] at hx
            have hh := huerr x hx
            unfold intervalSecantError
            rw [heSlope]
            linarith
          have hnew := hR.append_interval (b := b) (u,D-u) le_rfl
            (by dsimp; linarith [hcB.2.2.2.2])
            (by dsimp [D] at hw; dsimp; linarith [hcB.2.2.1]) hu.1.le
            (Or.inr ⟨heSlope,hpiece⟩) hdu.le
          refine ⟨R++[(u,D-u)],hnew,?_⟩
          have hloss := clipProfilePrefix_loss hr.le (hu.2.le.trans (by dsimp [D]; linarith))
            hF.actual_ordered hSD
          have hcount : ((Q.length : ℕ) : ℝ)+1 ≤ ((P++[c]).length : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (show Q.length < (P++[c]).length by simpa [hn] using hQlt)
          have hcost := mul_le_mul_of_nonneg_left hcount hr.le
          simp only [List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
          change (P++[c] |>.map Prod.snd).sum ≤ (Q.map Prod.snd).sum+(D-u)+r at hloss
          simp only [List.map_append,List.map_singleton,List.sum_append,List.sum_singleton] at hloss
          nlinarith
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
private theorem equal_width_sum (H : ℝ) (S : List (ℝ × ℝ))
    (hw : ∀ c ∈ S, c.2 = H) : (S.map Prod.snd).sum = H*(S.length : ℝ) := by
  induction S with
  | nil => simp
  | cons c S ih =>
    have ht := ih (fun d hd => hw d (by simp [hd]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [hw c (by simp),ht]
    ring
theorem quantitative_profile_slope_decomposition {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (f : ℝ → ℝ), LipschitzWith 2 f →
      ∀ (m ε s t : ℝ), 0 < m → 0 ≤ ε → s < t → f 0 = 0 →
      (∀ x ∈ Icc 0 m, t*x-ε*m ≤ f x) →
      ∃ R : List (ℝ × ℝ), StructuredProfilePieces f (τ*m) (2*η) s m R ∧
        m*(1-η^2-η-ε/(t-s)) ≤ (R.map Prod.snd).sum := by
  obtain ⟨τ,hτ,ht⟩ := quantitative_uniform_linear_decomposition (sq_pos_of_pos hη)
  refine ⟨η*τ,mul_pos hη hτ,?_⟩
  intro f hf m ε s t hm hε hst hf0 hlower
  obtain ⟨S,⟨H,hH,hHm,hHlow,hwidth⟩,hord,hcover,hcells⟩ := ht f hf 0 m hm
  have hF : ProfileCellFamily f H (η*H) η m m S := by
    constructor
    · apply hord.imp_of_mem
      intro c d hc _ hcd
      simpa only [hwidth c hc] using hcd
    · intro c hc
      have hb := hcells c hc
      have he := hwidth c hc
      refine ⟨hb.1,?_,?_,he.le,?_⟩
      · simpa only [zero_add,he] using hb.2.1
      · rw [he]
        nlinarith [mul_le_mul_of_nonneg_right hη1 hH.le]
      · simpa only [zero_add] using hb.2.1
    · intro c hc x hx
      have he := hwidth c hc
      simpa only [he] using (hcells c hc).2.2.2 x (by simpa only [he] using hx)
  obtain ⟨R,hR,hlen⟩ := merge_profile_cells hf hH hη hm hε hst hf0 hlower S m hm.le le_rfl hF
  have hsum := equal_width_sum H S hwidth
  have hsumBound : (S.map Prod.snd).sum ≤ m := by
    simpa only [sub_zero] using ordered_interval_length_le hm.le hord (by
      intro c hc
      have hb := hcells c hc
      exact ⟨hb.1,by simpa only [zero_add] using hb.2.1,by rw [hwidth c hc]; exact hH.le⟩)
  have hcost : η*H*(S.length : ℝ) ≤ η*m := by
    calc
      _ = η*(S.map Prod.snd).sum := by rw [hsum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsumBound hη.le
  refine ⟨R,⟨hR.ordered,?_,hR.alternatives⟩,?_⟩
  · intro c hc
    have hb := hR.bounds c hc
    refine ⟨hb.1,hb.2.1,?_⟩
    have he := mul_le_mul_of_nonneg_left hHlow hη.le
    nlinarith [hb.2.2]
  · have he : m*(1-η^2-η-ε/(t-s)) = m*(1-η^2)-η*m-ε*m/(t-s) := by ring
    rw [he]
    linarith
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
theorem planar_profile_scale_selection {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (N : ℕ), 0 < N → ∀ L : Finset (CellPath 2),
      L ⊆ cubePaths 2 N → ∀ (F : CellPath 2 → List ℕ) (B : ℕ), 0 < B →
      ∀ (p : CellPath 2) (ε s t : ℝ), 0 ≤ ε → s < t →
      (∀ i ≤ N/B+1,
        (blockProduct L F N B i p : ℝ)/(blockProduct L F N B (N/B+1) p : ℝ) ≤
          (2 : ℝ)^(ε*(N : ℝ)-t*(blockDepth N B i : ℝ))) →
      ∃ R : List (ℝ × ℝ),
        StructuredProfilePieces (fun x => regularizedProfile L F N B (N/B+1) p ((N : ℝ)*x))
          τ (2*η) s 1 R ∧
        1-η^2-η-ε/(t-s) ≤ (R.map Prod.snd).sum := by
  obtain ⟨τ,hτ,ht⟩ := quantitative_profile_slope_decomposition hη hη1
  refine ⟨τ,hτ,?_⟩
  intro N hN L hL F B hB p ε s t hε hst hcounts
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hlo : ∀ x ∈ Set.Icc (0 : ℝ) 1, t*x-ε*1 ≤
      regularizedProfile L F N B (N/B+1) p ((N : ℝ)*x) := by
    intro x hx
    have hh := regularizedProfile_lower_from_ratios hN hL F hB p hcounts hx
    simpa only [mul_div_cancel_right₀ ε hNR,mul_one] using hh
  have hz : (fun x : ℝ => regularizedProfile L F N B (N/B+1) p ((N : ℝ)*x)) 0 = 0 := by
    simp [regularizedProfile_zero]
  have hd := ht (fun x => regularizedProfile L F N B (N/B+1) p ((N : ℝ)*x))
    (planarProfile_lipschitz hN hL F B (N/B+1) p) 1 ε s t (by norm_num) hε hst hz hlo
  simpa only [mul_one,one_mul] using hd
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
theorem uniform_profile_endpoint_gain {κ s t : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100)
    (hs : κ ≤ s) (hs1 : s ≤ 1-8*κ) (ht : s+8*κ ≤ t) :
    ∃ B : ℕ, 0 < B ∧ Even B ∧ ∃ lam ζ : ℝ, 0 < lam ∧ 0 < ζ ∧
    ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, M ≤ m →
    ∀ L : Finset (CellPath 2), L ⊆ cubePaths 2 (m*B) →
    (2:ℝ)^(3*(m+1))*((2*B+1:ℕ):ℝ)^(m+1) ≤ (2:ℝ)^((lam/4)*(m*B:ℕ)) ∧
    ∀ (f : CellPath 2 → List ℕ) (p : CellPath 2) (Q : DyadicCube 2), Q.side = 1 →
      (∀ i ≤ m+1,
        (blockProduct L (blockLabel L (m*B) B f (m+1)) (m*B) B i p:ℝ)/
          (blockProduct L (blockLabel L (m*B) B f (m+1)) (m*B) B (m+1) p:ℝ) ≤
        (2:ℝ)^(lam*(m*B:ℕ)-t*(blockDepth (m*B) B i:ℝ))) →
      ProfileEndpointBound (m*B) B (m+1) L f p Q m 0 s ((2:ℝ)^(lam*(m*B:ℕ)))
        ((2:ℝ)^((s+ζ)*(m*B:ℕ))) := by
  obtain ⟨eg,η,Ng,heg,heg1,hη,hNg,hendpoint⟩ := rounded_profile_endpoint_gain hκ hκ1
  obtain ⟨α,hα,hακ,hαη,hαe⟩ := exists_profile_gain_accuracy hκ hη heg
  have hα1 : α ≤ 1 := by linarith
  obtain ⟨τ,hτ,hselect⟩ := planar_profile_scale_selection hα hα1
  let J := Nat.ceil (1/τ)
  obtain ⟨β,hβ,hβα,hβη,hβe⟩ := exists_profile_gain_budget hα hκ hη heg hτ J
  obtain ⟨B,hB,hBeven,lam,hlam,N0,hN0,hbudget⟩ := exists_profile_application_budget hβ J
  obtain ⟨M,hM,hgrid⟩ := exists_incidence_profile_grid_threshold hα hτ hκ Ng N0
  refine ⟨B,hB,hBeven,lam,η*κ/2,hlam,by positivity,M,hM,?_⟩
  intro m hm L hL
  have hm0 : 0 < m := hM.trans_le hm
  have hNmin := (hgrid m hm B hB).1
  have hentry := (hbudget m hm0 hNmin).2.2.2.2
  rw [Nat.mul_comm B m] at hentry
  refine ⟨hentry,?_⟩
  intro f p Q hQ hcounts
  let N := m*B
  let K := m+1
  let F := blockLabel L N B f K
  let g := fun x => regularizedProfile L F N B K p ((N:ℝ)*x)
  let H : ℝ := (4*(N+2)+11:ℕ)
  let G := (2:ℝ)^(3*K)*((2*B+1:ℕ):ℝ)^K
  let W := profileBudgetSequence H G ((2:ℝ)^(lam*(N:ℝ)))
  have hN : 0 < N := Nat.mul_pos hm0 hB
  have hNR : (0:ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨hNmin,hmesh,herror,hslack,hround,hlarge⟩ := hgrid m hm B hB
  have hb := hbudget m hm0 hNmin
  dsimp only at hb
  rw [Nat.mul_comm B m] at hb
  change (∀ j ≤ 2*J+1, W j ≤ (2:ℝ)^(β*(N:ℝ))) ∧
    (∀ j ≤ 2*J, ∀ A : ℝ, profileGeometryConstant K B (W j) A ≤ (2:ℝ)^((4*β)*(N:ℝ)+A)) ∧
    640*((N:ℝ)+3) ≤ (2:ℝ)^(β*(N:ℝ)) ∧ (43264*H^4)^(2*J) ≤ (2:ℝ)^(β*(N:ℝ)) ∧
    G ≤ (2:ℝ)^((lam/4)*(N:ℝ)) at hb
  have hlamβ : lam ≤ β := by
    have hh := (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp (hb.1 0 (by omega))
    change lam*(N:ℝ) ≤ β*(N:ℝ) at hh
    exact (mul_le_mul_iff_left₀ hNR).mp hh
  have hK : N/B+1 = K := by dsimp [N,K]; rw [Nat.mul_div_cancel m hB]
  have hcounts' : ∀ i ≤ N/B+1,
      (blockProduct L F N B i p:ℝ)/(blockProduct L F N B (N/B+1) p:ℝ) ≤
        (2:ℝ)^(lam*(N:ℝ)-t*(blockDepth N B i:ℝ)) := by
    rw [hK]
    exact hcounts
  obtain ⟨S,hS,hcover⟩ := hselect N hN L hL F B hB p lam (s+κ) t hlam.le (by linarith) hcounts'
  rw [hK] at hS
  change StructuredProfilePieces g τ (2*α) (s+κ) 1 S at hS
  let χ := α^2+α+lam/(t-(s+κ))
  have hcover' : 1-χ ≤ (S.map Prod.snd).sum := by
    dsimp [χ]
    linarith only [hcover]
  have hgrowth : t-lam ≤ g 1 := by
    have hh := regularizedProfile_lower_from_ratios hN hL F hB p hcounts'
      (x := 1) (show (1:ℝ) ∈ Icc 0 1 by simp)
    rw [hK] at hh
    simpa only [g,mul_one,mul_div_cancel_right₀ lam hNR.ne'] using hh
  have hcount : S.length ≤ J := by
    have hh := ordered_interval_count_bound (by norm_num : (0:ℝ) ≤ 1) hS.ordered
      (fun c hc => ⟨(hS.bounds c hc).1,(hS.bounds c hc).2.1,hτ.le.trans (hS.bounds c hc).2.2⟩)
      (fun c hc => (hS.bounds c hc).2.2)
    have hh' : (S.length:ℝ) ≤ 1/τ := by
      apply (le_div_iff₀ hτ).2
      simpa only [sub_zero,mul_comm] using hh
    exact Nat.cast_le.mp (hh'.trans (Nat.le_ceil _))
  have hround' : (2/(m:ℝ))*(S.length:ℝ) ≤ α := by
    have hcountR : (S.length:ℝ) ≤ 1/τ := by
      have hh := ordered_interval_count_bound (by norm_num : (0:ℝ) ≤ 1) hS.ordered
        (fun c hc => ⟨(hS.bounds c hc).1,(hS.bounds c hc).2.1,hτ.le.trans (hS.bounds c hc).2.2⟩)
        (fun c hc => (hS.bounds c hc).2.2)
      apply (le_div_iff₀ hτ).2
      simpa only [sub_zero,mul_comm] using hh
    calc
      _ ≤ (2/(m:ℝ))*(1/τ) := mul_le_mul_of_nonneg_left hcountR (by positivity)
      _ = 2/((m:ℝ)*τ) := by ring
      _ ≤ α := hround
  obtain ⟨hweak,hgain⟩ := profile_gain_parameters_close hκ hκ1 hα hακ hαη
    hβα hβη hlam.le hlamβ (show s ≤ 1 by linarith) ht
  exact hendpoint m B hm0 hB hBeven L hL f p Q hQ s t (2*α) τ β lam χ α (η*κ/2)
    hs hs1 (by positivity) hτ hβ hlam J S hS hgrowth hcover' ht hweak hmesh
    (by convert herror using 1 <;> (first | rfl | ring)) hslack hround' (by linarith) hcount hlarge hβe
    (by nlinarith only [hαe]) (by convert hgain using 1 <;> (first | rfl | ring))
    ⟨hb.2.1,hb.2.2.1,hb.2.2.2.1⟩
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
theorem block_profile_ratios_from_prefix {N B : ℕ} (hB : 0 < B)
    {L : Finset (CellPath 2)} (hL : L ⊆ cubePaths 2 N)
    (f : CellPath 2 → List ℕ) {p : CellPath 2} (hp : p ∈ L)
    {A D t : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hmass : (L.card:ℝ) ≤ D*((classLeaves L (blockLabel L N B f (N/B+1))
      (blockLabel L N B f (N/B+1) p)).card:ℝ))
    (hprefix : ∀ k ≤ N, ∀ q : CellPath 2,
      ((prefixFiber L k q).card:ℝ) ≤ A*(2:ℝ)^(-t*(k:ℝ))*(L.card:ℝ)) :
    ∀ i ≤ N/B+1,
      (blockProduct L (blockLabel L N B f (N/B+1)) N B i p:ℝ)/
        (blockProduct L (blockLabel L N B f (N/B+1)) N B (N/B+1) p:ℝ) ≤
      ((2:ℝ)^(N/B+1)*D*A)*(2:ℝ)^(-t*(blockDepth N B i:ℝ)) := by
  intro i hi
  let K := N/B+1
  let F := blockLabel L N B f K
  let C := classLeaves L F (F p)
  have hpC : p ∈ C := by simp [C,classLeaves,hp]
  have hCsub : C ⊆ L := Finset.filter_subset _ _
  have hc := blockClass_leaf_count hL B f K p hi (Finset.mem_image.mpr ⟨p,hpC,rfl⟩)
  have hr := blockClass_root_count hL hB f hp
  apply (div_le_iff₀ (Nat.cast_pos.mpr (blockProduct_pos L F N B K p))).2
  calc
    (blockProduct L F N B i p:ℝ) ≤ ((prefixFiber C (blockDepth N B i)
        (p.take (blockDepth N B i))).card:ℝ) := Nat.cast_le.mpr hc.1
    _ ≤ ((prefixFiber L (blockDepth N B i) (p.take (blockDepth N B i))).card:ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hCsub))
    _ ≤ A*(2:ℝ)^(-t*(blockDepth N B i:ℝ))*(L.card:ℝ) :=
      hprefix _ (Nat.sub_le N _) _
    _ ≤ A*(2:ℝ)^(-t*(blockDepth N B i:ℝ))*(D*(C.card:ℝ)) := by gcongr
    _ ≤ A*(2:ℝ)^(-t*(blockDepth N B i:ℝ))*(D*((2:ℝ)^K*
        (blockProduct L F N B K p:ℝ))) := by
      gcongr
      exact_mod_cast hr.2
    _ = _ := by ring
theorem exists_initial_profile_class {N B : ℕ} (hB : 0 < B)
    {L : Finset (CellPath 2)} (hL : L ⊆ cubePaths 2 N) (hLne : L.Nonempty)
    {A t lam : ℝ} (hA : 0 ≤ A)
    (hprefix : ∀ k ≤ N, ∀ q : CellPath 2,
      ((prefixFiber L k q).card:ℝ) ≤ A*(2:ℝ)^(-t*(k:ℝ))*(L.card:ℝ))
    (hcost : (2:ℝ)^(N/B+1)*((2*B+1:ℕ):ℝ)^(N/B+1)*A ≤ (2:ℝ)^(lam*(N:ℝ))) :
    ∃ p ∈ L,
      (L.card:ℝ) ≤ ((2*B+1:ℕ):ℝ)^(N/B+1)*
        ((classLeaves L (blockLabel L N B (fun _ => []) (N/B+1))
          (blockLabel L N B (fun _ => []) (N/B+1) p)).card:ℝ) ∧
      ∀ i ≤ N/B+1,
        (blockProduct L (blockLabel L N B (fun _ => []) (N/B+1)) N B i p:ℝ)/
          (blockProduct L (blockLabel L N B (fun _ => []) (N/B+1)) N B (N/B+1) p:ℝ) ≤
        (2:ℝ)^(lam*(N:ℝ)-t*(blockDepth N B i:ℝ)) := by
  obtain ⟨p,hp,hmass⟩ := exists_large_planar_block_class hL hLne B (N/B+1)
  have hmassR : (L.card:ℝ) ≤ ((2*B+1:ℕ):ℝ)^(N/B+1)*
      ((classLeaves L (blockLabel L N B (fun _ => []) (N/B+1))
        (blockLabel L N B (fun _ => []) (N/B+1) p)).card:ℝ) := by exact_mod_cast hmass
  refine ⟨p,hp,hmassR,?_⟩
  have hh := block_profile_ratios_from_prefix hB hL (fun _ => []) hp hA (by positivity) hmassR hprefix
  intro i hi
  calc
    _ ≤ ((2:ℝ)^(N/B+1)*((2*B+1:ℕ):ℝ)^(N/B+1)*A)*
        (2:ℝ)^(-t*(blockDepth N B i:ℝ)) := hh i hi
    _ ≤ (2:ℝ)^(lam*(N:ℝ))*(2:ℝ)^(-t*(blockDepth N B i:ℝ)) :=
      mul_le_mul_of_nonneg_right hcost (by positivity)
    _ = _ := by rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; congr 1; ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
theorem uniform_leaf_incidence_gain {κ s t : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100)
    (hs : κ ≤ s) (hs1 : s ≤ 1-8*κ) (ht : s+8*κ ≤ t) :
    ∃ B : ℕ, 0 < B ∧ Even B ∧ ∃ lam ζ : ℝ, 0 < lam ∧ 0 < ζ ∧
    ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, M ≤ m →
    ∀ L : Finset (CellPath 2), L ⊆ cubePaths 2 (m*B) → L.Nonempty →
      (∀ k ≤ m*B, ∀ q : CellPath 2,
        ((prefixFiber L k q).card:ℝ) ≤
          (2:ℝ)^((lam/4)*(m*B:ℕ))*(2:ℝ)^(-t*(k:ℝ))*(L.card:ℝ)) →
    ∀ Q : DyadicCube 2, Q.side = 1 →
    ∃ p ∈ L,
      let C := classLeaves L (blockLabel L (m*B) B (fun _ => []) (m+1))
        (blockLabel L (m*B) B (fun _ => []) (m+1) p);
      C.Nonempty ∧ (L.card:ℝ) ≤ (2:ℝ)^((lam/4)*(m*B:ℕ))*(C.card:ℝ) ∧
      ∀ a : ℝ, 0 < a → ∀ V : Space 2 → Finset (Space 2),
        QuarterPencilData (1/(2:ℝ)^(m*B+2)) s ((2:ℝ)^(lam*(m*B:ℕ))) a
          (quarterEndpointSet Q C 0 (m*B) []) V →
        (2:ℝ)^((s+ζ)*(m*B:ℕ)) ≤
          (((quarterEndpointSet Q C 0 (m*B) []).biUnion V).card:ℝ)/a := by
  obtain ⟨B,hB,hBeven,lam,ζ,hlam,hζ,M,hM,hgain⟩ := uniform_profile_endpoint_gain hκ hκ1 hs hs1 ht
  refine ⟨B,hB,hBeven,lam,ζ,hlam,hζ,M,hM,?_⟩
  intro m hm L hL hLne hprefix Q hQ
  have hm0 : 0 < m := hM.trans_le hm
  let N := m*B
  let K := m+1
  have hK : N/B+1 = K := by dsimp [N,K]; rw [Nat.mul_div_cancel m hB]
  obtain ⟨hlabel,hprofile⟩ := hgain m hm L hL
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hsmall : (2:ℝ)^(lam/4*(N:ℝ)) ≤ (2:ℝ)^(lam*(N:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by linarith only [hlam] : lam/4 ≤ lam) hN0)
  have hbase : (2:ℝ)^K*((2*B+1:ℕ):ℝ)^K ≤ (2:ℝ)^(lam/4*(N:ℝ)) := by
    apply le_trans _ hlabel
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply pow_le_pow_right₀ (by norm_num)
    dsimp [K]
    omega
  have hcost : (2:ℝ)^(N/B+1)*((2*B+1:ℕ):ℝ)^(N/B+1)*
      (2:ℝ)^((lam/4)*(N:ℝ)) ≤ (2:ℝ)^(lam*(N:ℝ)) := by
    rw [hK]
    calc
      _ ≤ (2:ℝ)^((lam/4)*(N:ℝ))*(2:ℝ)^((lam/4)*(N:ℝ)) :=
        mul_le_mul_of_nonneg_right hbase (by positivity)
      _ = (2:ℝ)^((lam/2)*(N:ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (by linarith only [hlam] : lam/2 ≤ lam) hN0)
  obtain ⟨p,hp,hmass,hcounts⟩ := exists_initial_profile_class hB hL hLne (by positivity) hprefix hcost
  rw [hK] at hmass hcounts
  let C := classLeaves L (blockLabel L N B (fun _ => []) K) (blockLabel L N B (fun _ => []) K p)
  have hpC : p ∈ C := by simp [C,classLeaves,hp]
  have hlabel' : ((2*B+1:ℕ):ℝ)^K ≤ (2:ℝ)^((lam/4)*(N:ℝ)) := by
    apply le_trans _ hbase
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  refine ⟨p,hp,⟨p,hpC⟩,hmass.trans (mul_le_mul_of_nonneg_right hlabel' (Nat.cast_nonneg _)),?_⟩
  intro a ha V hV
  have hb := hprofile (fun _ => []) p Q hQ hcounts
  have hzero : blockDepth N B m = 0 := by simp [blockDepth,N]
  have hroot : blockDepth N B 0 = N := by simp [blockDepth]
  have hW : 1 ≤ (2:ℝ)^(lam*(N:ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
  have hsub : C ⊆ prefixFiber C 0 [] := by simp [prefixFiber_zero]
  have hmassSelf : ((prefixFiber C 0 []).card:ℝ) ≤ (2:ℝ)^(lam*(N:ℝ))*(C.card:ℝ) := by
    rw [prefixFiber_zero]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) hW
  have hp0 : [] ∈ C.image (List.take (blockDepth N B m)) := by
    rw [hzero]
    exact Finset.mem_image.mpr ⟨p,hpC,by simp⟩
  have hv : QuarterPencilData (1/(2:ℝ)^(blockDepth N B 0-blockDepth N B m+2)) s
      ((2:ℝ)^(lam*(N:ℝ))) a (quarterEndpointSet Q C (blockDepth N B m) (blockDepth N B 0) []) V := by
    simpa only [hzero,hroot,Nat.sub_zero,N] using hV
  have hh := hb L (fun _ => []) p 0 [] hL hsub hmassSelf (Nat.zero_le _) [] hp0 a ha V hv
  simpa only [hzero,hroot,N] using hh
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
theorem cube_center_incident {δ : ℝ} (hδ : 0 ≤ δ) (Q : DyadicCube 2)
    {x l : Space 2} (hx : x ∈ Q.carrier) (hl : |l 0| ≤ 1/2)
    (hi : TubeIncident δ x l) (hsmall : 16*δ ≤ Q.side) :
    TubeIncident Q.side Q.center l := by
  have hside : 0 ≤ Q.side := (by positivity : 0 ≤ 16*δ).trans hsmall
  have h0 := Q.center_coordinate_bound hx 0
  have h1 := Q.center_coordinate_bound hx 1
  have hres := tube_residual_le hδ (hl.trans (by norm_num)) hi
  have hm : |l 0*(x 0-Q.center 0)| ≤ Q.side/4 := by
    rw [abs_mul]
    calc
      _ ≤ (1/2)*(Q.side/2) := mul_le_mul hl h0 (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hres' : |Q.center 1-l 0*Q.center 0-l 1| ≤ Q.side := by
    calc
      _ = |(x 1-l 0*x 0-l 1)+(Q.center 1-x 1)+l 0*(x 0-Q.center 0)| := by congr 1; ring
      _ ≤ |(x 1-l 0*x 0-l 1)+(Q.center 1-x 1)|+|l 0*(x 0-Q.center 0)| := abs_add_le _ _
      _ ≤ (|x 1-l 0*x 0-l 1|+|Q.center 1-x 1|)+|l 0*(x 0-Q.center 0)| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 2*δ+Q.side/2+Q.side/4 := by rw [abs_sub_comm (Q.center 1)]; gcongr
      _ ≤ _ := by linarith
  have hden : 0 < Real.sqrt (1+(l 0)^2) := Real.sqrt_pos.mpr (by positivity)
  have hden1 : 1 ≤ Real.sqrt (1+(l 0)^2) := by
    exact (Real.one_le_sqrt).mpr (by nlinarith only [sq_nonneg (l 0)])
  apply (div_le_iff₀ hden).2
  exact hres'.trans (le_mul_of_one_le_right hside hden1)
theorem root_leaf_quarter_incident {N : ℕ} (Q : DyadicCube 2) (hQ : Q.side = 1)
    {r : CellPath 2} (hr : r ∈ cubePaths 2 N) {δ : ℝ} (hδ : 0 ≤ δ)
    {x l : Space 2} (hx : x ∈ (Q.descendant r).carrier) (hl : |l 0| ≤ 1/2)
    (hi : TubeIncident δ x l) (hsmall : 16*δ ≤ 1/(2:ℝ)^N) :
    TubeIncident (1/(2:ℝ)^(N+2)) (quarterEndpointPoint Q 0 [] r)
      (localCellLine 4 (Q.center 0) (Q.center 1) l) := by
  have hside : (Q.descendant r).side = 1/(2:ℝ)^N := by
    rw [Q.descendant_side,(mem_cubePaths _ _ _).mp hr,hQ]
  have hc := cube_center_incident hδ (Q.descendant r) hx hl hi (hside.symm ▸ hsmall)
  have hh := localCellLine_incident (by norm_num : (0:ℝ) < 4)
    (Q.center 0) (Q.center 1) (Q.descendant r).center l hc
  have hwidth : (Q.descendant r).side/4 = 1/(2:ℝ)^(N+2) := by
    rw [hside,pow_add]
    norm_num
    ring
  rw [hwidth] at hh
  simpa only [quarterEndpointPoint,pow_zero,div_one,DyadicCube.descendant] using hh
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
theorem quarterEndpointSet_root {N : ℕ} (Q : DyadicCube 2)
    {C : Finset (CellPath 2)} (hC : C ⊆ cubePaths 2 N) :
    quarterEndpointSet Q C 0 N [] = C.image (quarterEndpointPoint Q 0 []) := by
  have he : C.image (List.take N) = C := by
    ext p
    constructor
    · rintro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      have hlen := (mem_cubePaths _ _ _).mp (hC hq)
      simpa only [← hlen,List.take_length] using hq
    · intro hp
      exact Finset.mem_image.mpr ⟨p,hp,by rw [← (mem_cubePaths _ _ _).mp (hC hp),List.take_length]⟩
  rw [quarterEndpointSet,prefixChildren,prefixFiber_zero,he]
theorem transport_pencils_to_leaf_centers {N : ℕ} (Q : DyadicCube 2)
    (hQ : Q.side = 1) (hcenter : Q.center = 0)
    (P : Finset (Space 2)) (l : Space 2 → CellPath 2)
    (hleaf : ∀ x ∈ P, l x ∈ cubePaths 2 N ∧ x ∈ (Q.descendant (l x)).carrier)
    {C : Finset (CellPath 2)} (hCP : C ⊆ P.image l)
    {δ s K W a b : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) (hK : 1 ≤ K)
    (hsmall : 16*δ ≤ 1/(2:ℝ)^N) (hsize : b ≤ W*a) (hbudget : K*4^s ≤ W)
    (V : Space 2 → Finset (Space 2))
    (hV : ∀ x ∈ P, a ≤ ((V x).card:ℝ) ∧ ((V x).card:ℝ) ≤ b ∧
      InBoundedLineChart (V x) ∧ FiniteSeparatedAt (1/(2:ℝ)^N) (V x) ∧
      NormalizedFiniteBallBound δ s K (V x) ∧
      ∀ u ∈ V x, |u 0| ≤ 1/2 ∧ TubeIncident δ x u) :
    ∃ T : Space 2 → Finset (Space 2),
      QuarterPencilData (1/(2:ℝ)^(N+2)) s W a (quarterEndpointSet Q C 0 N []) T ∧
      (((quarterEndpointSet Q C 0 N []).biUnion T).card:ℝ) ≤ ((P.biUnion V).card:ℝ) := by
  have hCN : C ⊆ cubePaths 2 N := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (hCP hr)
    exact (hleaf x hx).1
  let F := fun x => quarterEndpointPoint Q 0 [] (l x)
  let Z := quarterEndpointSet Q C 0 N []
  have hZP : Z ⊆ P.image F := by
    dsimp [Z]
    rw [quarterEndpointSet_root Q hCN]
    intro z hz
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (hCP hr)
    exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
  let q := Function.invFunOn F (P : Set (Space 2))
  have hq (z : Space 2) (hz : z ∈ Z) : q z ∈ P ∧ F (q z) = z :=
    Function.invFunOn_pos (Finset.mem_image.mp (hZP hz))
  let A := localCellLine 4 0 0
  let T := fun z => (V (q z)).image A
  have hwidth : (1/(2:ℝ)^N)/4 = 1/(2:ℝ)^(N+2) := by rw [pow_add]; norm_num; ring
  have hδwidth : δ/4 ≤ 1/(2:ℝ)^(N+2) := by rw [← hwidth]; linarith
  refine ⟨T,?_,?_⟩
  · intro z hz
    obtain ⟨hqP,hqz⟩ := hq z hz
    obtain ⟨hlo,hhi,hchart,hsep,hball,hinc⟩ := hV (q z) hqP
    have hcard : ((T z).card:ℝ) = ((V (q z)).card:ℝ) := by
      dsimp [T,A]
      rw [Finset.card_image_of_injective _ (localCellLine_injective (by norm_num) 0 0)]
    refine ⟨hlo.trans_eq hcard.symm,hcard.trans_le (hhi.trans hsize),
      localCellLine_four_chart _ hchart,?_,?_,?_⟩
    · rw [← hwidth]
      exact localCellLine_four_separated _ hsep
    · have hb := localCellLine_four_regular hδ hs hK _ hball
      intro w r hr hr1
      have hh := hb w r (hδwidth.trans hr) hr1
      exact hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg ((by positivity : (0:ℝ) ≤ δ/4).trans (hδwidth.trans hr)) _)) (Nat.cast_nonneg _))
    · intro u hu
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
      have hv' := hinc v hv
      refine ⟨hv'.1,?_⟩
      have hh := root_leaf_quarter_incident Q hQ (hleaf (q z) hqP).1 hδ.le
        (hleaf (q z) hqP).2 hv'.1 hv'.2 hsmall
      simp only [hcenter,PiLp.zero_apply] at hh
      change TubeIncident _ (F (q z)) (A v) at hh
      simpa only [hqz] using hh
  · apply Nat.cast_le.mpr
    apply le_trans (Finset.card_le_card (show Z.biUnion T ⊆ (P.biUnion V).image A from ?_))
      Finset.card_image_le
    intro u hu
    obtain ⟨z,hz,hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨q z,(hq z hz).1,hv⟩)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
theorem leaf_image_prefix_power_bound {δ t K : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (hK : 1 ≤ K)
    {P : Finset (Space 2)} (hball : NormalizedFiniteBallBound δ t K P)
    (Q : DyadicCube 2) (hQ : Q.side = 1) {N : ℕ}
    (l : Space 2 → CellPath 2) (hl : Set.InjOn l (P : Set (Space 2)))
    (hleaf : ∀ x ∈ P, l x ∈ cubePaths 2 N ∧ x ∈ (Q.descendant (l x)).carrier)
    (hsmall : δ ≤ 1/(2:ℝ)^N) :
    ∀ k ≤ N, ∀ p : CellPath 2,
      ((prefixFiber (P.image l) k p).card:ℝ) ≤
        (K*2^t)*(2:ℝ)^(-t*(k:ℝ))*((P.image l).card:ℝ) := by
  intro k hk p
  let r := 2/(2:ℝ)^k
  have hr : 0 < r := by dsimp [r]; positivity
  have hdr : δ ≤ r := by
    calc
      _ ≤ 1/(2:ℝ)^N := hsmall
      _ ≤ 1/(2:ℝ)^k := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
      _ ≤ _ := by
        dsimp [r]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hc : ((prefixFiber (P.image l) k p).card:ℝ) ≤ K*r^t*((P.image l).card:ℝ) := by
    by_cases hr1 : r ≤ 1
    · apply leaf_image_prefix_count_bound hδ (zero_le_one.trans hK) hball Q (by rw [hQ]; norm_num)
        hk hl hleaf hdr hr1
      rw [hQ]
      have hsqrt : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
      dsimp [r]
      calc
        _ ≤ 2*(1/(2:ℝ)^k) := mul_le_mul_of_nonneg_right hsqrt (by positivity)
        _ = _ := by ring
    · have htotal : ((prefixFiber (P.image l) k p).card:ℝ) ≤ ((P.image l).card:ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
      have hp : 1 ≤ r^t := Real.one_le_rpow (le_of_lt (lt_of_not_ge hr1)) ht
      exact htotal.trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
        (one_le_mul_of_one_le_of_one_le hK hp))
  have hpow : r^t = (2:ℝ)^t*(2:ℝ)^(-t*(k:ℝ)) := by
    dsimp [r]
    rw [show (2:ℝ)/(2:ℝ)^k = 2*(1/(2:ℝ)^k) by ring,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),dyadic_inverse_power_eq]
  rw [hpow] at hc
  convert hc using 1 <;> (first | rfl | ring)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
theorem uniform_centered_planar_incidence {κ s t : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1/100)
    (hs : κ ≤ s) (hs1 : s ≤ 1-8*κ) (ht : s+8*κ ≤ t) :
    ∃ B : ℕ, 0 < B ∧ Even B ∧ ∃ lam ζ : ℝ, 0 < lam ∧ 0 < ζ ∧
    ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, M ≤ m →
    ∀ Q : DyadicCube 2, Q.side = 1 → Q.center = 0 →
    ∀ δ K a b : ℝ, 0 < δ → 1 ≤ K → 0 < a →
      16*δ ≤ 1/(2:ℝ)^(m*B) →
      K*2^t ≤ (2:ℝ)^((lam/4)*(m*B:ℕ)) →
      K*4^s ≤ (2:ℝ)^(lam*(m*B:ℕ)) → b ≤ (2:ℝ)^(lam*(m*B:ℕ))*a →
    ∀ P : Finset (Space 2), P.Nonempty → (∀ x ∈ P, x ∈ Q.carrier) →
      FiniteSeparatedAt (2/(2:ℝ)^(m*B)) P → NormalizedFiniteBallBound δ t K P →
    ∀ V : Space 2 → Finset (Space 2),
      (∀ x ∈ P, a ≤ ((V x).card:ℝ) ∧ ((V x).card:ℝ) ≤ b ∧
        InBoundedLineChart (V x) ∧ FiniteSeparatedAt (1/(2:ℝ)^(m*B)) (V x) ∧
        NormalizedFiniteBallBound δ s K (V x) ∧
        ∀ u ∈ V x, |u 0| ≤ 1/2 ∧ TubeIncident δ x u) →
      (2:ℝ)^((s+ζ)*(m*B:ℕ)) ≤ ((P.biUnion V).card:ℝ)/a := by
  obtain ⟨B,hB,hBeven,lam,ζ,hlam,hζ,M,hM,hgain⟩ := uniform_leaf_incidence_gain hκ hκ1 hs hs1 ht
  refine ⟨B,hB,hBeven,lam,ζ,hlam,hζ,M,hM,?_⟩
  intro m hm Q hQ hcenter δ K a b hδ hK ha hsmall hpointbudget hpencilbudget hsize P hP hcarry hsep hball V hV
  have ht0 : 0 ≤ t := by linarith
  have hs0 : 0 ≤ s := hκ.le.trans hs
  have hQpos : 0 < Q.side := by rw [hQ]; norm_num
  have hsmall' : Real.sqrt 2*(Q.side/(2:ℝ)^(m*B)) < 2/(2:ℝ)^(m*B) := by
    rw [hQ]
    have hh : Real.sqrt 2 < 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]
    have hp := mul_lt_mul_of_pos_right hh (show 0 < 1/(2:ℝ)^(m*B) by positivity)
    convert hp using 1 <;> (first | rfl | ring)
  obtain ⟨l,hleaf,hinj⟩ := exists_planar_leaf_injection hsep Q hQpos hcarry (m*B) hsmall'
  let L := P.image l
  have hL : L ⊆ cubePaths 2 (m*B) := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
    exact (hleaf x hx).1
  have hpref := leaf_image_prefix_power_bound hδ ht0 hK hball Q hQ l hinj hleaf
    (show δ ≤ 1/(2:ℝ)^(m*B) by linarith)
  have hpref' : ∀ k ≤ m*B, ∀ q : CellPath 2,
      ((prefixFiber L k q).card:ℝ) ≤ (2:ℝ)^((lam/4)*(m*B:ℕ))*
        (2:ℝ)^(-t*(k:ℝ))*(L.card:ℝ) := by
    intro k hk q
    exact (hpref k hk q).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpointbudget (by positivity)) (Nat.cast_nonneg _))
  obtain ⟨p,_,_,_,hCG⟩ := hgain m hm L hL (hP.image l) hpref' Q hQ
  let C := classLeaves L (blockLabel L (m*B) B (fun _ => []) (m+1))
    (blockLabel L (m*B) B (fun _ => []) (m+1) p)
  have hCP : C ⊆ P.image l := Finset.filter_subset _ _
  obtain ⟨T,hT,hunion⟩ := transport_pencils_to_leaf_centers Q hQ hcenter P l hleaf hCP
    hδ hs0 hK hsmall hsize hpencilbudget V hV
  exact (hCG a ha T hT).trans (div_le_div_of_nonneg_right hunion ha.le)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem planar_separated_subset_at {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 ≤ ρ)
    (S : Finset (Space 2)) (hS : S.Nonempty) (hsep : FiniteSeparatedAt δ S) :
    ∃ P ⊆ S, P.Nonempty ∧ FiniteSeparatedAt ρ P ∧
      (S.card:ℝ) ≤ (2*ρ/δ+1)^2*(P.card:ℝ) := by
  obtain ⟨P,hPS,hPsep,hcover⟩ := exists_separated_cover S hρ
  have hP : P.Nonempty := by
    obtain ⟨x,hx⟩ := hS
    obtain ⟨y,hy,_⟩ := hcover x hx
    exact ⟨y,hy⟩
  refine ⟨P,hPS,hP,hPsep,?_⟩
  have hc : ∀ y ∈ P, ((S.filter fun x => dist x y ≤ ρ).card:ℝ) ≤ (2*ρ/δ+1)^2 := by
    intro y _
    exact separated_ball_card (S.filter fun x => dist x y ≤ ρ) y hδ hρ
      (fun x hx z hz hne => hsep x (Finset.mem_filter.mp hx).1 z (Finset.mem_filter.mp hz).1 hne)
      (fun x hx => (Finset.mem_filter.mp hx).2)
  simpa only [mul_comm] using selected_points_card_lower S id P hcover hc
theorem thin_pencils_to_scale {δ ρ s K a b : ℝ} (hδ : 0 < δ) (hρ : 0 ≤ ρ)
    (hK : 1 ≤ K) (ha : 0 < a) (P : Finset (Space 2))
    (V : Space 2 → Finset (Space 2))
    (hV : ∀ x ∈ P, a ≤ ((V x).card:ℝ) ∧ ((V x).card:ℝ) ≤ b ∧
      FiniteSeparatedAt δ (V x) ∧ NormalizedFiniteBallBound δ s K (V x)) :
    ∃ U : Space 2 → Finset (Space 2), ∀ x ∈ P,
      U x ⊆ V x ∧ a/(2*ρ/δ+1)^2 ≤ ((U x).card:ℝ) ∧ ((U x).card:ℝ) ≤ b ∧
      FiniteSeparatedAt ρ (U x) ∧
      NormalizedFiniteBallBound δ s (K*(2*ρ/δ+1)^2) (U x) := by
  have hF : 0 < (2*ρ/δ+1)^2 := by positivity
  have hex : ∀ x, ∃ T : Finset (Space 2), x ∈ P →
      T ⊆ V x ∧ T.Nonempty ∧ FiniteSeparatedAt ρ T ∧
      ((V x).card:ℝ) ≤ (2*ρ/δ+1)^2*(T.card:ℝ) := by
    intro x
    by_cases hx : x ∈ P
    · have hv := hV x hx
      have hn : (V x).Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (ha.trans_le hv.1))
      obtain ⟨T,hT⟩ := planar_separated_subset_at hδ hρ (V x) hn hv.2.2.1
      exact ⟨T,fun _ => hT⟩
    · exact ⟨∅,fun h => False.elim (hx h)⟩
  choose U hU using hex
  refine ⟨U,?_⟩
  intro x hx
  obtain ⟨hUV,_,hsep,hsize⟩ := hU x hx
  have hv := hV x hx
  refine ⟨hUV,(div_le_iff₀ hF).2 (by simpa only [mul_comm] using hv.1.trans hsize),
    (Nat.cast_le.mpr (Finset.card_le_card hUV)).trans hv.2.1,hsep,?_⟩
  exact normalized_finite_ball_bound_subset hδ.le (zero_le_one.trans hK) hUV hsize hv.2.2.2
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
variable {d : ℕ}
theorem normalizeToSphere_measurable (w₀ : Sphere d) :
    Measurable (normalizeToSphere w₀) := by
  apply Measurable.subtype_mk
  exact Measurable.ite (by simp)
    measurable_const (measurable_id.norm.inv.smul measurable_id)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped Pointwise
theorem sphereMap_cone_preimage {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d)
    (s : Set (Sphere d)) :
    Ioo (0 : ℝ) 1 • ((↑) '' ((sphereMap e) ⁻¹' s)) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
  ext x
  constructor
  · rintro ⟨r,hr,y,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨r,hr,e w,⟨sphereMap e w,hw,rfl⟩,by simp⟩
  · rintro ⟨r,hr,y,⟨w,hw,rfl⟩,heq⟩
    refine ⟨r,hr,e.symm w,⟨sphereMap e.symm w,?_,rfl⟩,?_⟩
    · change sphereMap e (sphereMap e.symm w) ∈ s
      convert hw using 1
      apply Subtype.ext
      simp [sphereMap]
    · have hh := congrArg e.symm heq
      simpa using hh
theorem sphereMap_measurePreserving {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d) :
    MeasurePreserving (sphereMap e) (sphereMeasure d) (sphereMeasure d) := by
  have hm := (continuous_sphereMap e).measurable
  refine ⟨hm,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs]
  unfold sphereMeasure
  rw [Measure.toSphere_apply' _ (hm hs),Measure.toSphere_apply' _ hs,sphereMap_cone_preimage]
  rw [e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding]
theorem sphere_integral_rotation {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d)
    (f : Sphere d → ℂ) :
    (∫ w, f (sphereMap e w) ∂sphereMeasure d) = ∫ w, f w ∂sphereMeasure d :=
  (sphereMap_measurePreserving e).integral_comp (sphereHomeomorph e).measurableEmbedding f
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem perpendicularPart_self_adjoint (w u v : E) :
    inner ℝ (perpendicularPart w u) v = inner ℝ u (perpendicularPart w v) := by
  simp only [perpendicularPart, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm u w]
  ring
theorem perpendicularPart_orthogonal {w : E} (hw : ‖w‖ = 1) (v : E) :
    inner ℝ w (perpendicularPart w v) = 0 := by
  simp only [perpendicularPart, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hw, one_pow, mul_one, sub_self]
theorem perpendicularPart_inner_original {w : E} (hw : ‖w‖ = 1) (v : E) :
    inner ℝ (perpendicularPart w v) v = ‖perpendicularPart w v‖^2 := by
  have hp := perpendicularPart_orthogonal hw v
  have hp' : inner ℝ (perpendicularPart w v) w = 0 := by
    rw [real_inner_comm, hp]
  have hid : v = perpendicularPart w v + inner ℝ w v • w := by
    dsimp [perpendicularPart]
    abel
  calc
    _ = inner ℝ (perpendicularPart w v)
        (perpendicularPart w v + inner ℝ w v • w) :=
      congrArg (inner ℝ (perpendicularPart w v)) hid
    _ = _ := by
      rw [inner_add_right, real_inner_smul_right, hp', mul_zero, add_zero,
        real_inner_self_eq_norm_sq]
theorem exists_unit_tangent {w : E} (hw : ‖w‖ = 1) (v : E)
    (hne : perpendicularPart w v ≠ 0) :
    ∃ t : E, ‖t‖ = 1 ∧ inner ℝ w t = 0 ∧
      inner ℝ t v = ‖perpendicularPart w v‖ := by
  let p := perpendicularPart w v
  have hp : 0 < ‖p‖ := norm_pos_iff.mpr hne
  refine ⟨‖p‖⁻¹ • p, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  · rw [real_inner_smul_right, perpendicularPart_orthogonal hw v, mul_zero]
  · rw [real_inner_smul_left, perpendicularPart_inner_original hw v]
    dsimp only [p]
    field_simp
theorem angular_phase_derivative_error {w w₀ t : E}
    (hw : ‖w‖ = 1) (hw₀ : ‖w₀‖ = 1) (ht : ‖t‖ = 1)
    (htan : inner ℝ w₀ t = 0) (v d : E) :
    |inner ℝ (perpendicularPart w t) v - inner ℝ t d| ≤
      ‖v-d‖ + 2 * ‖w-w₀‖ * ‖d‖ := by
  have hbase : inner ℝ t (perpendicularPart w₀ d) = inner ℝ t d := by
    have htzero : inner ℝ t w₀ = 0 := by rw [real_inner_comm, htan]
    simp only [perpendicularPart, inner_sub_right, real_inner_smul_right,
      htzero, mul_zero, sub_zero]
  rw [perpendicularPart_self_adjoint, ← hbase, ← inner_sub_right]
  calc
    _ ≤ ‖t‖ * ‖perpendicularPart w v - perpendicularPart w₀ d‖ := abs_real_inner_le_norm _ _
    _ = ‖perpendicularPart w v - perpendicularPart w₀ d‖ := by rw [ht, one_mul]
    _ ≤ _ := perpendicularPart_test_error hw hw₀ v d
theorem perpendicular_failure_nonstationary {w₀ d : E} (hw₀ : ‖w₀‖ = 1)
    {τ : ℝ} (hτ : 0 < τ) (hbad : τ < ‖perpendicularPart w₀ d‖) :
    ∃ t : E, ‖t‖ = 1 ∧ inner ℝ w₀ t = 0 ∧
      ∀ w v : E, ‖w‖ = 1 →
        ‖v-d‖ + 2 * ‖w-w₀‖ * ‖d‖ ≤ τ/2 →
        τ/2 ≤ |inner ℝ (perpendicularPart w t) v| := by
  have hne : perpendicularPart w₀ d ≠ 0 := by
    intro he
    rw [he, norm_zero] at hbad
    linarith
  obtain ⟨t, ht, htan, hvalue⟩ := exists_unit_tangent hw₀ d hne
  refine ⟨t, ht, htan, ?_⟩
  intro w v hw herr
  have he := (angular_phase_derivative_error hw hw₀ ht htan v d).trans herr
  rw [hvalue] at he
  have habs := abs_sub_le ‖perpendicularPart w₀ d‖
    (inner ℝ (perpendicularPart w t) v) 0
  rw [sub_zero, abs_of_nonneg (norm_nonneg _), sub_zero, abs_sub_comm] at habs
  linarith
theorem longitudinal_failure_nonstationary {w₁ w₂ z₁ z₂ : E}
    (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1)
    (v₁ v₂ d₁ d₂ : E) {τ : ℝ}
    (hbad : τ < |inner ℝ z₁ d₁ + inner ℝ z₂ d₂|)
    (herr : (‖v₁-d₁‖ + ‖w₁-z₁‖ * ‖d₁‖) +
      (‖v₂-d₂‖ + ‖w₂-z₂‖ * ‖d₂‖) ≤ τ/2) :
    τ/2 ≤ |inner ℝ w₁ v₁ + inner ℝ w₂ v₂| := by
  have he₁ := longitudinal_test_error hw₁ v₁ d₁ (z := z₁)
  have he₂ := longitudinal_test_error hw₂ v₂ d₂ (z := z₂)
  have he : |(inner ℝ w₁ v₁ + inner ℝ w₂ v₂) -
      (inner ℝ z₁ d₁ + inner ℝ z₂ d₂)| ≤ τ/2 := by
    calc
      _ = |(inner ℝ w₁ v₁ - inner ℝ z₁ d₁) +
          (inner ℝ w₂ v₂ - inner ℝ z₂ d₂)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans ((add_le_add he₁ he₂).trans herr)
  have ht := abs_sub_le (inner ℝ z₁ d₁ + inner ℝ z₂ d₂)
    (inner ℝ w₁ v₁ + inner ℝ w₂ v₂) 0
  rw [sub_zero, sub_zero, abs_sub_comm] at ht
  linarith
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem normalizedLine_norm (a t : E) {u : ℝ} (hne : a + u • t ≠ 0) :
    ‖normalizedLine a t u‖ = 1 := by
  rw [normalizedLine,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
private theorem norm_line_hasDerivAt (a t : E) {u : ℝ} (hne : a + u • t ≠ 0) :
    HasDerivAt (fun x : ℝ => ‖a + x • t‖)
      (inner ℝ (a + u • t) t / ‖a + u • t‖) u := by
  have hz : HasDerivAt (fun x : ℝ => a + x • t) t u := by
    simpa using ((hasDerivAt_id u).smul_const t).const_add a
  have hsq := hz.norm_sq
  have hh := hsq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
  have he : (2 * inner ℝ (a + u • t) t) / (2 * Real.sqrt (‖a+u•t‖^2)) =
      inner ℝ (a+u•t) t / ‖a+u•t‖ := by
    rw [Real.sqrt_sq (norm_nonneg _)]
    ring
  rw [he] at hh
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hh
theorem normalizedLine_hasDerivAt (a t : E) {u : ℝ} (hne : a + u • t ≠ 0) :
    HasDerivAt (normalizedLine a t)
      (‖a + u • t‖⁻¹ • perpendicularPart (normalizedLine a t u) t) u := by
  have hz : HasDerivAt (fun x : ℝ => a + x • t) t u := by
    simpa using ((hasDerivAt_id u).smul_const t).const_add a
  have hi := (norm_line_hasDerivAt a t hne).inv (norm_ne_zero_iff.mpr hne)
  have hh := hi.smul hz
  convert hh using 1
  · rfl
  · simp only [normalizedLine,perpendicularPart,real_inner_smul_left,smul_sub,smul_smul,
      div_eq_mul_inv,neg_mul]
    module
theorem normalizedLine_phase_hasDerivAt (a t Δ : E) {u : ℝ} (hne : a + u • t ≠ 0) :
    HasDerivAt (fun x => inner ℝ (normalizedLine a t x) Δ)
      (‖a+u•t‖⁻¹ * inner ℝ (perpendicularPart (normalizedLine a t u) t) Δ) u := by
  simpa only [inner_zero_right,add_zero,zero_add,real_inner_smul_left] using
    (normalizedLine_hasDerivAt a t hne).inner ℝ (hasDerivAt_const u Δ)
theorem normalizedLine_phase_nonstationary (a t Δ : E) {u τ : ℝ}
    (hne : a+u•t ≠ 0) (hnorm : ‖a+u•t‖ ≤ 2) (hτ : 0 ≤ τ)
    (hderiv : τ/2 ≤ |inner ℝ (perpendicularPart (normalizedLine a t u) t) Δ|) :
    τ/4 ≤ |deriv (fun x => inner ℝ (normalizedLine a t x) Δ) u| := by
  rw [(normalizedLine_phase_hasDerivAt a t Δ hne).deriv,abs_mul,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne))]
  have hhalf : (1/2 : ℝ) ≤ ‖a+u•t‖⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (norm_pos_iff.mpr hne) hnorm
  calc
    τ/4 = (1/2 : ℝ)*(τ/2) := by ring
    _ ≤ ‖a+u•t‖⁻¹ * |inner ℝ (perpendicularPart (normalizedLine a t u) t) Δ| :=
      mul_le_mul hhalf hderiv (by positivity) (by positivity)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem norm_normalization_sub_le {w z : E} (hw : ‖w‖ = 1) (hz : z ≠ 0) :
    ‖‖z‖⁻¹ • z - w‖ ≤ 2*‖z-w‖ := by
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have he : ‖z‖⁻¹ • z - w = (z-w) + (‖z‖⁻¹-1) • z := by module
  have hnorm : ‖(‖z‖⁻¹-1) • z‖ = |‖z‖-1| := by
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _ = |(‖z‖⁻¹-1)*‖z‖| := by rw [abs_mul,abs_of_nonneg (norm_nonneg z)]
      _ = |1-‖z‖| := by rw [sub_mul,inv_mul_cancel₀ hzn,one_mul]
      _ = _ := abs_sub_comm _ _
  rw [he]
  calc
    _ ≤ ‖z-w‖ + ‖(‖z‖⁻¹-1) • z‖ := norm_add_le _ _
    _ = ‖z-w‖ + |‖z‖-1| := by rw [hnorm]
    _ ≤ ‖z-w‖ + ‖z-w‖ := by
      exact add_le_add le_rfl (by simpa only [hw] using abs_norm_sub_norm_le z w)
    _ = _ := by ring
theorem tangent_chart_nonzero {w h : E} (hw : ‖w‖ = 1) (hh : inner ℝ w h = 0) :
    w+h ≠ 0 := by
  intro he
  have hi := congrArg (inner ℝ w) he
  simp only [inner_add_right,real_inner_self_eq_norm_sq,hw,one_pow,hh,add_zero,
    inner_zero_right] at hi
  norm_num at hi
theorem perpendicular_failure_chart_nonstationary {w₀ d : E}
    (hw₀ : ‖w₀‖ = 1) {τ : ℝ} (hτ : 0 < τ)
    (hbad : τ < ‖perpendicularPart w₀ d‖) :
    ∃ t : E, ‖t‖ = 1 ∧ inner ℝ w₀ t = 0 ∧
      ∀ (y v : E) (u : ℝ), inner ℝ w₀ y = 0 → ‖y+u•t‖ ≤ 1 →
        ‖v-d‖ + 4*‖y+u•t‖*‖d‖ ≤ τ/2 →
        τ/4 ≤ |deriv (fun x => inner ℝ (normalizedLine (w₀+y) t x) v) u| := by
  obtain ⟨t,ht,htan,hfield⟩ := perpendicular_failure_nonstationary hw₀ hτ hbad
  refine ⟨t,ht,htan,?_⟩
  intro y v u hy hsmall herr
  have hh : inner ℝ w₀ (y+u•t) = 0 := by
    simp only [inner_add_right,real_inner_smul_right,hy,htan,mul_zero,add_zero]
  have hne : (w₀+y)+u•t ≠ 0 := by
    rw [add_assoc]
    exact tangent_chart_nonzero hw₀ hh
  have hnorm : ‖(w₀+y)+u•t‖ ≤ 2 := by
    rw [add_assoc]
    exact (norm_add_le _ _).trans (by rw [hw₀]; linarith)
  have hnear : ‖normalizedLine (w₀+y) t u - w₀‖ ≤ 2*‖y+u•t‖ := by
    have hp := norm_normalization_sub_le hw₀ hne
    simpa only [normalizedLine,add_assoc,add_sub_cancel_left] using hp
  have hfield' := hfield (normalizedLine (w₀+y) t u) v
    (normalizedLine_norm _ _ hne) (by
      have hm := mul_le_mul_of_nonneg_right hnear (norm_nonneg d)
      nlinarith)
  exact normalizedLine_phase_nonstationary _ _ _ hne hnorm hτ.le hfield'
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
private theorem partialSecond_smooth {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (n : ℕ) : ContDiff ℝ ∞ (partialSecond F n) := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const
private theorem partialSecond_eq {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (n : ℕ) (s u : ℝ) :
    partialSecond F n (s,u) = iteratedDeriv n (fun x => F (s,x)) u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    have hp : HasDerivAt (fun x : ℝ => (s,x)) (0,1) u :=
      (hasDerivAt_const u s).prodMk (hasDerivAt_id u)
    have hh := ((partialSecond_smooth hF n).differentiable (by simp) (s,u)).hasFDerivAt.comp_hasDerivAt u hp
    rw [iteratedDeriv_succ]
    change fderiv ℝ (partialSecond F n) (s,u) (0,1) = _
    rw [← hh.deriv]
    congr 1
    funext x
    exact ih x
private theorem uniform_section_derivatives {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ u ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv n (fun x => F (s,x)) u| ≤ C := by
  have hc := (partialSecond_smooth hF n).continuous.abs
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hc.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro s hs u hu
  rw [← partialSecond_eq hF]
  exact (hC ⟨(s,u),⟨hs,hu⟩,rfl⟩).trans (le_max_left _ _)
theorem chartLineKernel_smooth : ContDiff ℝ ∞ chartLineKernel := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ => 1+p.1^2+p.2^2) := by fun_prop
  exact (h.sqrt (fun p => by positivity)).inv (fun p => by positivity)
theorem chartLineKernel_derivatives (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ u ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv n (fun x => chartLineKernel (s,x)) u| ≤ C :=
  uniform_section_derivatives chartLineKernel_smooth n
theorem chartLineLinearKernel_derivatives (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ u ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv n (fun x => x * chartLineKernel (s,x)) u| ≤ C :=
  uniform_section_derivatives (contDiff_snd.mul chartLineKernel_smooth) n
theorem chartDensityKernel_smooth (d : ℕ) : ContDiff ℝ ∞ (chartDensityKernel d) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ => 1+p.1^2+p.2^2) := by fun_prop
  exact h.rpow_const_of_ne (fun p => by positivity)
theorem chartDensityKernel_derivatives (d n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ u ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv n (fun x => chartDensityKernel d (s,x)) u| ≤ C :=
  uniform_section_derivatives (chartDensityKernel_smooth d) n
section InnerProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem tangent_line_norm_sq {w y t : E} (hw : ‖w‖ = 1) (ht : ‖t‖ = 1)
    (hwy : inner ℝ w y = 0) (hwt : inner ℝ w t = 0)
    (hyt : inner ℝ y t = 0) (u : ℝ) :
    ‖(w+y)+u•t‖^2 = 1+‖y‖^2+u^2 := by
  rw [norm_add_sq_real,norm_add_sq_real,inner_add_left,real_inner_smul_right,
    real_inner_smul_right,hwy,hwt,hyt,hw,norm_smul,ht,Real.norm_eq_abs]
  simp only [one_pow,mul_zero,zero_add,mul_one,sq_abs]
  ring
theorem tangent_line_phase_eq {w y t : E} (hw : ‖w‖ = 1) (ht : ‖t‖ = 1)
    (hwy : inner ℝ w y = 0) (hwt : inner ℝ w t = 0)
    (hyt : inner ℝ y t = 0) (v : E) (u : ℝ) :
    inner ℝ (normalizedLine (w+y) t u) v =
      inner ℝ (w+y) v * chartLineKernel (‖y‖,u) +
        inner ℝ t v * (u * chartLineKernel (‖y‖,u)) := by
  have hn : ‖(w+y)+u•t‖ = Real.sqrt (1+‖y‖^2+u^2) := by
    rw [← tangent_line_norm_sq hw ht hwy hwt hyt,Real.sqrt_sq (norm_nonneg _)]
  simp only [normalizedLine,real_inner_smul_left,inner_add_left,hn,chartLineKernel]
  ring
theorem tangent_line_phase_smooth {w y t : E} (hw : ‖w‖ = 1) (ht : ‖t‖ = 1)
    (hwy : inner ℝ w y = 0) (hwt : inner ℝ w t = 0)
    (hyt : inner ℝ y t = 0) (v : E) :
    ContDiff ℝ ∞ (fun u => inner ℝ (normalizedLine (w+y) t u) v) := by
  simp_rw [tangent_line_phase_eq hw ht hwy hwt hyt]
  have hk : ContDiff ℝ ∞ (fun u => chartLineKernel (‖y‖,u)) :=
    chartLineKernel_smooth.comp (contDiff_const.prodMk contDiff_id)
  exact (contDiff_const.mul hk).add (contDiff_const.mul (contDiff_id.mul hk))
theorem tangent_line_phase_derivatives (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (w y t v : E),
      ‖w‖ = 1 → ‖t‖ = 1 → inner ℝ w y = 0 → inner ℝ w t = 0 →
      inner ℝ y t = 0 → ‖y‖ ≤ 1 → ∀ u ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv n (fun x => inner ℝ (normalizedLine (w+y) t x) v) u| ≤ B*‖v‖ := by
  obtain ⟨C,hC,hCb⟩ := chartLineKernel_derivatives n
  obtain ⟨D,hD,hDb⟩ := chartLineLinearKernel_derivatives n
  refine ⟨2*C+D,by positivity,?_⟩
  intro w y t v hw ht hwy hwt hyt hy u hu
  have hys : ‖y‖ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [norm_nonneg y],hy⟩
  have hk : ContDiff ℝ ∞ (fun x => chartLineKernel (‖y‖,x)) :=
    chartLineKernel_smooth.comp (contDiff_const.prodMk contDiff_id)
  have hl : ContDiff ℝ ∞ (fun x : ℝ => x * chartLineKernel (‖y‖,x)) :=
    contDiff_id.mul hk
  have ha : |inner ℝ (w+y) v| ≤ 2*‖v‖ := by
    apply (abs_real_inner_le_norm _ _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_add_le _ _).trans (by rw [hw]; linarith)
  have hb : |inner ℝ t v| ≤ ‖v‖ := by
    simpa only [ht,one_mul] using abs_real_inner_le_norm t v
  simp_rw [tangent_line_phase_eq hw ht hwy hwt hyt]
  rw [iteratedDeriv_fun_add (f := fun x => inner ℝ (w+y) v * chartLineKernel (‖y‖,x))
    (g := fun x => inner ℝ t v * (x * chartLineKernel (‖y‖,x)))
    ((contDiff_const.mul hk).of_le (by norm_cast; exact le_top)).contDiffAt
    ((contDiff_const.mul hl).of_le (by norm_cast; exact le_top)).contDiffAt,
    iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field]
  calc
    _ ≤ |inner ℝ (w+y) v * iteratedDeriv n (fun x => chartLineKernel (‖y‖,x)) u| +
        |inner ℝ t v * iteratedDeriv n (fun x => x*chartLineKernel (‖y‖,x)) u| := abs_add_le _ _
    _ = |inner ℝ (w+y) v| * |iteratedDeriv n (fun x => chartLineKernel (‖y‖,x)) u| +
        |inner ℝ t v| * |iteratedDeriv n (fun x => x*chartLineKernel (‖y‖,x)) u| := by rw [abs_mul,abs_mul]
    _ ≤ (2*‖v‖)*C + ‖v‖*D := add_le_add
      (mul_le_mul ha (hCb _ hys _ hu) (abs_nonneg _) (by positivity))
      (mul_le_mul hb (hDb _ hys _ hu) (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring
end InnerProduct
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem northLift_continuous (n : ℕ) : Continuous (@northLift n) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)).comp
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_const
  · simpa only [Fin.cons_succ] using (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j)
theorem gnomonicChart_continuous (n : ℕ) : Continuous (@gnomonicChart n) := by
  apply Continuous.subtype_mk
  exact ((northLift_continuous n).norm.inv₀ (fun x =>
    norm_ne_zero_iff.mpr (northLift_ne_zero x))).smul (northLift_continuous n)
theorem gnomonicChart_mem_hemisphere {n : ℕ} (x : Space n) :
    gnomonicChart x ∈ northHemisphere n := by
  change 0 < (gnomonicChart x : Space (n+1)) 0
  rw [gnomonicChart_zero]
  exact inv_pos.mpr (norm_pos_iff.mpr (northLift_ne_zero x))
theorem gnomonicChart_coordinate_ratio {n : ℕ} (x : Space n) (i : Fin n) :
    (gnomonicChart x : Space (n+1)) i.succ / (gnomonicChart x : Space (n+1)) 0 = x i := by
  rw [gnomonicChart_succ,gnomonicChart_zero]
  have h := norm_ne_zero_iff.mpr (northLift_ne_zero x)
  field_simp
theorem gnomonicChart_injective (n : ℕ) : Function.Injective (@gnomonicChart n) := by
  intro x y h
  apply PiLp.ext
  intro i
  rw [← gnomonicChart_coordinate_ratio x i,← gnomonicChart_coordinate_ratio y i,h]
theorem gnomonicDensity_pos {n : ℕ} (x : Space n) : 0 < gnomonicDensity x :=
  Real.rpow_pos_of_pos (by positivity) _
theorem gnomonicDensity_continuous (n : ℕ) : Continuous (@gnomonicDensity n) := by
  change Continuous (fun x : Space n => (1+‖x‖^2)^(-((n+1 : ℕ) : ℝ)/2))
  have h : Continuous (fun x : Space n => 1+‖x‖^2) :=
    continuous_const.add (continuous_norm.pow 2)
  exact h.rpow_const (fun x => Or.inl (ne_of_gt (by positivity)))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
variable {n : ℕ}
theorem tripleGram_polynomial {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) : tripleGram a b c =
      gramPolynomial (inner ℝ a a) (inner ℝ b b) (inner ℝ c c)
        (inner ℝ a b) (inner ℝ a c) (inner ℝ b c) := by
  simp only [tripleGram,Matrix.det_fin_three,Matrix.gram_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  rw [real_inner_comm b a,real_inner_comm c a,real_inner_comm c b]
  unfold gramPolynomial
  ring
theorem tripleGram_nonnegative {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) : 0 ≤ tripleGram a b c :=
  (Matrix.posSemidef_gram ℝ ![a,b,c]).det_nonneg
theorem tripleGram_smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) (r s t : ℝ) :
    tripleGram (r • a) (s • b) (t • c) = (r*s*t)^2*tripleGram a b c := by
  rw [tripleGram_polynomial,tripleGram_polynomial]
  simp only [inner_smul_left,inner_smul_right,conj_trivial]
  unfold gramPolynomial
  ring
theorem northLift_inner (x y : Space n) :
    inner ℝ (northLift x) (northLift y) = 1+inner ℝ x y := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_succ]
  simp only [northLift_zero,northLift_succ,RCLike.inner_apply,conj_trivial,map_one,one_mul]
theorem northLift_tripleGram_identity (p q r : Space n) :
    tripleGram (northLift p) (northLift q) (northLift r) =
      tripleGram p (q-p) (r-p) + ‖q-p‖^2*‖r-p‖^2-(inner ℝ (q-p) (r-p))^2 := by
  rw [tripleGram_polynomial,tripleGram_polynomial]
  simp only [northLift_inner,← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,
    real_inner_comm]
  unfold gramPolynomial
  ring
theorem northLift_tripleGram_lower (p q r : Space n) :
    ‖q-p‖^2*‖r-p‖^2-(inner ℝ (q-p) (r-p))^2 ≤
      tripleGram (northLift p) (northLift q) (northLift r) := by
  rw [northLift_tripleGram_identity]
  linarith [tripleGram_nonnegative p (q-p) (r-p)]
theorem gnomonic_tripleGram (p q r : Space n) :
    tripleGram (gnomonicChart p : Space (n+1)) (gnomonicChart q : Space (n+1))
      (gnomonicChart r : Space (n+1)) =
    (‖northLift p‖⁻¹*‖northLift q‖⁻¹*‖northLift r‖⁻¹)^2*
      tripleGram (northLift p) (northLift q) (northLift r) := by
  exact tripleGram_smul _ _ _ _ _ _
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped BigOperators
variable {d : ℕ}
theorem unit_entry_determinant_bound (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ i j, |M i j| ≤ 1) : |M.det| ≤ (d.factorial:ℝ) := by
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin d), |((Equiv.Perm.sign σ : ℤ):ℝ)*∏ i, M (σ i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), (1:ℝ) := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul,abs_unit_intCast,one_mul,Finset.abs_prod]
      exact (Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hM (σ i) i)).trans_eq
        (by simp)
    _ = _ := by simp [Fintype.card_perm]
theorem unit_entry_adjugate_bound (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ i j, |M i j| ≤ 1) (i j : Fin d) : |M.adjugate i j| ≤ (d.factorial:ℝ) := by
  rw [Matrix.adjugate_apply]
  apply unit_entry_determinant_bound
  intro a b
  by_cases ha : a = j
  · subst a
    by_cases hb : b = i <;> simp [Matrix.updateRow_apply,hb]
  · simpa only [Matrix.updateRow_apply,ha,ite_false] using hM a b
theorem unit_entry_inverse_bound (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ i j, |M i j| ≤ 1) (i j : Fin d) : |M⁻¹ i j| ≤ (d.factorial:ℝ)/|M.det| := by
  rw [Matrix.inv_def,Matrix.smul_apply,Ring.inverse_eq_inv,smul_eq_mul,abs_mul,abs_inv]
  calc
    _ ≤ |M.det|⁻¹*(d.factorial:ℝ) :=
      mul_le_mul_of_nonneg_left (unit_entry_adjugate_bound M hM i j) (inv_nonneg.mpr (abs_nonneg _))
    _ = _ := by rw [div_eq_mul_inv,mul_comm]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d : ℕ}
theorem gaussianBandConstant_pos : 0 < gaussianBandConstant := by
  unfold gaussianBandConstant
  positivity
theorem standard_gaussian_density_bound :
    gaussianReal 0 1 ≤ ENNReal.ofReal ((Real.sqrt (2*Real.pi))⁻¹) • (volume : Measure ℝ) := by
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num)]
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards with x
  apply ENNReal.ofReal_le_ofReal
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  have he : Real.exp (-x^2/2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (mul_one _)
theorem standard_gaussian_band {r : ℝ} (_hr : 0 ≤ r) :
    gaussianReal 0 1 (Icc (-r) r) ≤ ENNReal.ofReal (gaussianBandConstant*r) := by
  calc
    _ ≤ (ENNReal.ofReal ((Real.sqrt (2*Real.pi))⁻¹) • (volume : Measure ℝ)) (Icc (-r) r) :=
      standard_gaussian_density_bound _
    _ = _ := by
      rw [Measure.smul_apply,smul_eq_mul,Real.volume_Icc,← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold gaussianBandConstant
      ring
theorem gaussian_unit_inner_law {w : Space d} (hw : ‖w‖ = 1) :
    (stdGaussian (Space d)).map (innerSL ℝ w) = gaussianReal 0 1 := by
  rw [IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,variance_dual_stdGaussian,
    innerSL_apply_norm,hw]
  norm_num
theorem gaussian_unit_inner_band {w : Space d} (hw : ‖w‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    stdGaussian (Space d) {x | |inner ℝ w x| ≤ r} ≤ ENNReal.ofReal (gaussianBandConstant*r) := by
  have he : {x : Space d | |inner ℝ w x| ≤ r} = (innerSL ℝ w) ⁻¹' Icc (-r) r := by
    ext x
    simp only [mem_ofPred_eq,mem_preimage,mem_Icc,innerSL_apply_apply,abs_le]
  rw [he,← Measure.map_apply (innerSL ℝ w).continuous.measurable measurableSet_Icc,
    gaussian_unit_inner_law hw]
  exact standard_gaussian_band hr
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open NormedSpace
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem normalize_dist_le {v w : E} {c : ℝ} (hc : 0 < c)
    (hv : c ≤ ‖v‖) (hw : c ≤ ‖w‖) :
    dist (normalize v) (normalize w) ≤ (2 / c) * dist v w := by
  have hvpos : 0 < ‖v‖ := hc.trans_le hv
  have hwne : w ≠ 0 := norm_pos_iff.mp (hc.trans_le hw)
  have hscale : ‖v‖ * dist (normalize v) (normalize w) ≤ 2 * dist v w := by
    calc
      ‖v‖ * dist (normalize v) (normalize w) =
          dist (‖v‖ • normalize v) (‖v‖ • normalize w) := by
        rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      _ ≤ dist (‖v‖ • normalize v) (‖w‖ • normalize w) +
          dist (‖w‖ • normalize w) (‖v‖ • normalize w) := dist_triangle _ _ _
      _ = dist v w + |‖w‖ - ‖v‖| := by
        have he : dist (‖w‖ • normalize w) (‖v‖ • normalize w) = |‖w‖ - ‖v‖| := by
          rw [dist_eq_norm, ← sub_smul, norm_smul, norm_normalize hwne,
            Real.norm_eq_abs, mul_one]
        rw [he, norm_smul_normalize, norm_smul_normalize]
      _ ≤ dist v w + dist w v :=
        add_le_add le_rfl (by simpa only [dist_eq_norm] using abs_norm_sub_norm_le w v)
      _ = 2 * dist v w := by rw [dist_comm w v]; ring
  calc
    dist (normalize v) (normalize w) ≤ (2 * dist v w) / ‖v‖ := by
      apply (le_div_iff₀ hvpos).mpr
      simpa only [mul_comm] using hscale
    _ ≤ (2 * dist v w) / c :=
      div_le_div_of_nonneg_left (by positivity) hc hv
    _ = (2 / c) * dist v w := by ring
theorem normalize_map_radial (P : E →L[ℝ] F) {x y : E} (hxy : y ≠ x) :
    normalize (P (normalize (y - x))) = normalize (P y - P x) := by
  change normalize (P (‖y - x‖⁻¹ • (y - x))) = _
  rw [map_smul, normalize_smul_of_pos
    (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))), map_sub]
theorem normalized_projection_dist_le (P : E →L[ℝ] F) {c : ℝ} (hc : 0 < c)
    (hP : ‖P‖ ≤ 1) {v w : E} (hv : c ≤ ‖P v‖) (hw : c ≤ ‖P w‖) :
    dist (normalize (P v)) (normalize (P w)) ≤ (2 / c) * dist v w := by
  apply (normalize_dist_le hc hv hw).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    dist (P v) (P w) ≤ ‖P‖ * dist v w := by
      simpa only [dist_eq_norm, map_sub] using P.le_opNorm (v - w)
    _ ≤ 1 * dist v w := mul_le_mul_of_nonneg_right hP dist_nonneg
    _ = dist v w := one_mul _
end
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
variable {d : ℕ}
theorem directionSliceBand_projection_lower (V : Submodule ℝ (Space d))
    {w : Sphere d} {δ : ℝ} (hw : w ∈ directionSliceBand V δ) :
    1-δ ≤ ‖V.starProjection (w:Space d)‖ := by
  have he : (w:Space d) = V.starProjection (w:Space d)+Vᗮ.starProjection (w:Space d) := by
    rw [Submodule.starProjection_orthogonal_val]
    abel
  have hh := norm_add_le (V.starProjection (w:Space d)) (Vᗮ.starProjection (w:Space d))
  rw [← he,sphere_norm] at hh
  change ‖Vᗮ.starProjection (w:Space d)‖ ≤ δ at hw
  linarith
theorem norm_sub_normalize (v : Space d) (hv : v ≠ 0) :
    ‖v-normalize v‖ = |‖v‖-1| := by
  calc
    _ = ‖(‖v‖-1) • normalize v‖ := by
      congr 1
      rw [sub_smul,norm_smul_normalize,one_smul]
    _ = _ := by rw [norm_smul,norm_normalize hv,Real.norm_eq_abs,mul_one]
theorem directionSliceBand_normalize_error (V : Submodule ℝ (Space d))
    {w : Sphere d} {δ : ℝ} (hδ : δ < 1) (hw : w ∈ directionSliceBand V δ) :
    ‖normalize (V.starProjection (w:Space d))-(w:Space d)‖ ≤ 2*δ := by
  have hp : V.starProjection (w:Space d) ≠ 0 := norm_pos_iff.mp
    ((sub_pos.mpr hδ).trans_le (directionSliceBand_projection_lower V hw))
  have herr : ‖V.starProjection (w:Space d)-(w:Space d)‖ ≤ δ := by
    change ‖Vᗮ.starProjection (w:Space d)‖ ≤ δ at hw
    simpa only [Submodule.starProjection_orthogonal_val,norm_sub_rev] using hw
  have hnorm : |‖V.starProjection (w:Space d)‖-1| ≤ δ := by
    simpa only [sphere_norm] using (abs_norm_sub_norm_le _ (w:Space d)).trans herr
  calc
    _ ≤ ‖normalize (V.starProjection (w:Space d))-V.starProjection (w:Space d)‖+
        ‖V.starProjection (w:Space d)-(w:Space d)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ δ+δ := add_le_add (by rw [norm_sub_rev,norm_sub_normalize _ hp]; exact hnorm) herr
    _ = _ := by ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory ProbabilityTheory
variable {d : ℕ}
theorem gaussian_orthogonal_projection (V : Submodule ℝ (Space d)) :
    (stdGaussian (Space d)).map V.orthogonalProjectionOnto = stdGaussian V := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply,integral_map V.orthogonalProjectionOnto.continuous.measurable.aemeasurable
    (by fun_prop)]
  simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  rw [← charFun_apply,charFun_stdGaussian,charFun_stdGaussian]
  rfl
end Falconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Finset
theorem finiteMin_le {ι : Type} {s : Finset ι} (f : ι → ℝ)
    {i : ι} (hi : i ∈ s) : finiteMin s f ≤ f i := by
  rw [finiteMin, dif_pos ⟨i, hi⟩]
  exact Finset.inf'_le f hi
theorem le_finiteMin {ι : Type} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) {c : ℝ} (h : ∀ i ∈ s, c ≤ f i) : c ≤ finiteMin s f := by
  rw [finiteMin, dif_pos hs]
  exact Finset.le_inf' hs f h
theorem depthPairs_nonempty {a t Q : ℕ} (hQ : 0 < Q) (hw : a + Q ≤ t) :
    (depthPairs a t Q).Nonempty := by
  refine ⟨(a,a+Q), mem_depthPairs.mpr ?_⟩
  omega
theorem potential_le (A : ℕ → ℝ) {a t Q i j : ℕ}
    (hi : a ≤ i) (hij : i < j) (hjt : j ≤ t) (hgap : i + Q ≤ j) :
    potential A a t Q ≤ A i + A j :=
  finiteMin_le _ (mem_depthPairs.mpr ⟨hi,hij,hjt,hgap⟩)
theorem le_potential (A : ℕ → ℝ) {a t Q : ℕ} (hQ : 0 < Q)
    (hw : a+Q ≤ t) {c : ℝ}
    (h : ∀ i j, a ≤ i → i < j → j ≤ t → i+Q ≤ j → c ≤ A i + A j) :
    c ≤ potential A a t Q := by
  apply le_finiteMin (depthPairs_nonempty hQ hw)
  rintro ⟨i,j⟩ hij
  obtain ⟨hi, hij, hjt, hgap⟩ := mem_depthPairs.mp hij
  exact h i j hi hij hjt hgap
theorem potential_mono (A : ℕ → ℝ) {a b u t Q : ℕ}
    (hQ : 0 < Q) (hw : b+Q ≤ u) (hab : a ≤ b) (hut : u ≤ t) :
    potential A a t Q ≤ potential A b u Q := by
  apply le_potential A hQ hw
  intro i j hbi hij hju hgap
  exact potential_le A (hab.trans hbi) hij (hju.trans hut) hgap
theorem prefix_payment (A : ℕ → ℝ) {a p v t Q i₀ : ℕ}
    (hQ : 0 < Q) (hw : p+Q ≤ v) (hai : a ≤ i₀) (hip : i₀ ≤ p)
    (hvt : v ≤ t) (hcontrolled : ∀ i, p ≤ i → i+Q ≤ v → A p ≤ A i) :
    potential A a t Q + (A p - A i₀) ≤ potential A p v Q := by
  apply le_potential A hQ hw
  intro i j hpi hij hjv hgap
  have hparent := potential_le A hai (by omega : i₀ < j) (by omega : j ≤ t)
    (by omega : i₀+Q ≤ j)
  have hAi := hcontrolled i hpi (by omega)
  linarith
theorem suffix_payment (A : ℕ → ℝ) {a p t Q j₀ : ℕ}
    (hQ : 0 < Q) (hw : a+Q ≤ p) (hpj : p ≤ j₀) (hjt : j₀ ≤ t)
    (hcontrolled : ∀ j, a+Q ≤ j → j ≤ p → A p ≤ A j) :
    potential A a t Q + (A p - A j₀) ≤ potential A a p Q := by
  apply le_potential A hQ hw
  intro i j hai hij hjp hgap
  have hparent := potential_le A hai (by omega : i < j₀) hjt
    (by omega : i+Q ≤ j₀)
  have hAj := hcontrolled j (by omega) hjp
  linarith
theorem direct_origin_payment (A : ℕ → ℝ) {a p v b u l r L q Q i₀ : ℕ}
    (hq : 0 < q) (hQ : Q = 10*q) (hw : p+Q ≤ v)
    (hai : a ≤ i₀) (hip : i₀ ≤ p) (hlp : l ≤ p) (hpr : p ≤ r)
    (hl : l ≤ b+2*q) (hr : u ≤ r+2*q) (hLu : b+2*L ≤ u)
    (hv : v ≤ a+2*L) (hmin : A i₀ < A p)
    (hinner : ∀ n, l ≤ n → n ≤ r → A p ≤ A n) :
    potential A a v Q + (A p - A i₀) ≤ potential A p v Q := by
  have hi₀l : i₀ < l := by
    by_contra h
    have := hinner i₀ (by omega) (by omega)
    linarith
  apply prefix_payment A (by omega) hw hai hip (le_refl v)
  intro i hpi hiQ
  apply hinner i (by omega) (by omega)
theorem potential_lower (A : ℕ → ℝ) {a t Q : ℕ} (hQ : 0 < Q)
    (hw : a+Q ≤ t) {b : ℝ} (h : ∀ i, a ≤ i → i ≤ t → b ≤ A i) :
    2*b ≤ potential A a t Q := by
  apply le_potential A hQ hw
  intro i j hai hij hjt hgap
  have hi := h i hai (by omega)
  have hj := h j (by omega) hjt
  linarith
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Finset
theorem intervalMin_attained (A : ℕ → ℝ) {a t : ℕ} (hat : a ≤ t) :
    ∃ i, a ≤ i ∧ i ≤ t ∧ intervalMin A a t = A i := by
  have hn : (Finset.Icc a t).Nonempty := ⟨a, Finset.mem_Icc.mpr ⟨le_rfl,hat⟩⟩
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' hn A
  exact ⟨i,(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2,
    by simpa only [intervalMin, finiteMin, dif_pos hn] using he⟩
theorem intervalMin_le (A : ℕ → ℝ) {a t i : ℕ} (hai : a ≤ i) (hit : i ≤ t) :
    intervalMin A a t ≤ A i := finiteMin_le A (Finset.mem_Icc.mpr ⟨hai,hit⟩)
theorem height_nonneg (A : ℕ → ℝ) {a p : ℕ} (hap : a ≤ p) :
    0 ≤ height A a p := sub_nonneg.mpr (intervalMin_le A hap le_rfl)
theorem policy_prefix_payment (A : ℕ → ℝ) {a p v t l r q : ℕ}
    (hq : 0 < q) (hw : p+10*q ≤ v) (hap : a ≤ p) (hvt : v ≤ t)
    (hlp : l ≤ p) (htr : t ≤ r+2*q)
    (hinner : ∀ n, l ≤ n → n ≤ r → A p ≤ A n) :
    potential A a t (10*q) + height A a p ≤ potential A p v (10*q) := by
  obtain ⟨i,hai,hip,hmin⟩ := intervalMin_attained A hap
  unfold height
  rw [hmin]
  apply prefix_payment A (by omega) hw hai hip hvt
  intro n hpn hnv
  exact hinner n (by omega) (by omega)
theorem policy_suffix_payment (A : ℕ → ℝ) {a p t l r q : ℕ}
    (hq : 0 < q) (hw : a+10*q ≤ p) (hpt : p ≤ t)
    (hla : l ≤ a+2*q) (hpr : p ≤ r)
    (hinner : ∀ n, l ≤ n → n ≤ r → A p ≤ A n) :
    potential A a t (10*q) + (A p - intervalMin A p t) ≤
      potential A a p (10*q) := by
  obtain ⟨j,hpj,hjt,hmin⟩ := intervalMin_attained A hpt
  rw [hmin]
  apply suffix_payment A (by omega) hw hpj hjt
  intro n han hnp
  exact hinner n (by omega) (by omega)
theorem policy_direct_payment (A : ℕ → ℝ) {a p v b u l r L q : ℕ}
    (hq : 0 < q) (hw : p+10*q ≤ v) (hap : a ≤ p)
    (hlp : l ≤ p) (hpr : p ≤ r) (hl : l ≤ b+2*q) (hr : u ≤ r+2*q)
    (hLu : b+2*L ≤ u) (hv : v ≤ a+2*L)
    (hinner : ∀ n, l ≤ n → n ≤ r → A p ≤ A n) :
    potential A a v (10*q) + height A a p ≤ potential A p v (10*q) := by
  obtain ⟨i,hai,hip,hmin⟩ := intervalMin_attained A hap
  by_cases hcost : 0 < height A a p
  · have hi : A i < A p := by unfold height at hcost; rw [hmin] at hcost; linarith
    simpa only [height, hmin] using
      direct_origin_payment A hq rfl hw hai hip hlp hpr hl hr hLu hv hi hinner
  · have hz : height A a p = 0 := le_antisymm (not_lt.mp hcost) (height_nonneg A hap)
    rw [hz, add_zero]
    exact potential_mono A (by omega) hw hap le_rfl
theorem branch_cost_bound (V C : ℕ → ℝ) (n : ℕ)
    (hpay : ∀ k < n, V k + C k ≤ V (k+1)) :
    ∑ k ∈ Finset.range n, C k ≤ V n - V 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hs := ih (fun k hk => hpay k (by omega))
    have hn := hpay n (by omega)
    linarith
theorem profile_increments_telescope (A : ℕ → ℝ) (start : ℕ → ℕ) (n : ℕ) :
    ∑ k ∈ Finset.range n, -2 * (A (start (k+1)) - A (start k)) =
      2*A (start 0) - 2*A (start n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring
theorem nearby_pair {a t f Q : ℕ} (hQ : 0 < Q) (hw : a+Q ≤ t)
    (haf : a ≤ f) (hft : f ≤ t) :
    ∃ i j, a ≤ i ∧ i < j ∧ j ≤ t ∧ i+Q = j ∧
      i ≤ f ∧ f ≤ j ∧ f ≤ i+Q ∧ j ≤ f+Q := by
  refine ⟨max a (f-Q), max a (f-Q)+Q, ?_⟩
  omega
theorem potential_near_final (A : ℕ → ℝ) {a t f Q : ℕ} {e : ℝ}
    (hQ : 0 < Q) (hw : a+Q ≤ t) (haf : a ≤ f) (hft : f ≤ t)
    (hlocal : ∀ i, a ≤ i → i ≤ t → i ≤ f+Q → f ≤ i+Q → A i ≤ A f+e) :
    potential A a t Q ≤ 2*A f+2*e := by
  obtain ⟨i,j,hai,hij,hjt,hgap,hif,hfj,hfi,hjf⟩ := nearby_pair hQ hw haf hft
  have hp := potential_le A (Q := Q) hai hij hjt (by omega)
  have hi := hlocal i hai (by omega) (by omega) hfi
  have hj := hlocal j (by omega) hjt hjf (by omega)
  linarith
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Finset
theorem exists_last_crossing (B : ℕ → ℝ) (N : ℕ) (β : ℝ) (h0 : B 0 ≤ β) :
    ∃ c, c ≤ N ∧ B c ≤ β ∧ ∀ n, c < n → n ≤ N → β < B n := by
  classical
  let s := (Finset.range (N+1)).filter fun n => B n ≤ β
  have hs : s.Nonempty := ⟨0, by simp [s,h0]⟩
  refine ⟨s.max' hs, ?_, ?_, ?_⟩
  · have := (Finset.mem_filter.mp (s.max'_mem hs)).1
    exact Nat.le_of_lt_succ (Finset.mem_range.mp this)
  · exact (Finset.mem_filter.mp (s.max'_mem hs)).2
  · intro n hcn hn
    by_contra h
    have hmem : n ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),not_lt.mp h⟩
    have := s.le_max' n hmem
    omega
theorem last_crossing_tail (B : ℕ → ℝ) {N c : ℕ} {β e : ℝ}
    (hcN : c ≤ N) (hc : B c ≤ β) (hN : β < B N) (he : 0 ≤ e)
    (hlast : ∀ n, c < n → n ≤ N → β < B n)
    (hstep : ∀ n < N, B (n+1) ≤ B n+e) :
    c < N ∧ ∀ n, c ≤ n → n ≤ N → β-e ≤ B n := by
  have hcN' : c < N := by
    by_contra h
    have : c = N := by omega
    subst c
    linarith
  refine ⟨hcN', ?_⟩
  intro n hcn hnN
  by_cases hnc : n = c
  · subst n
    have := hlast (c+1) (by omega) (by omega)
    have := hstep c hcN'
    linarith
  · have := hlast n (by omega) hnN
    linarith
theorem min_step (A B : ℕ → ℝ) {n : ℕ} {e : ℝ}
    (hA : A (n+1) ≤ A n+e) (hB : B (n+1) ≤ B n+e) :
    min (A (n+1)) (B (n+1)) ≤ min (A n) (B n)+e := by
  by_cases h : A n ≤ B n
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans hA
  · rw [min_eq_right (le_of_not_ge h)]
    exact (min_le_right _ _).trans hB
theorem min_height_le (A B : ℕ → ℝ) (c : ℕ) {β d : ℝ}
    (hc : min (A c) (B c) ≤ β)
    (hA : ∀ n ≤ c, -d ≤ A n) (hB : ∀ n ≤ c, -d ≤ B n) :
    min (height A 0 c) (height B 0 c) ≤ β+d := by
  have hminA : -d ≤ intervalMin A 0 c := by
    obtain ⟨i,_,hi,he⟩ := intervalMin_attained A (Nat.zero_le c)
    rw [he]
    exact hA i hi
  have hminB : -d ≤ intervalMin B 0 c := by
    obtain ⟨i,_,hi,he⟩ := intervalMin_attained B (Nat.zero_le c)
    rw [he]
    exact hB i hi
  rcases le_total (A c) (B c) with h | h
  · rw [min_eq_left h] at hc
    apply (min_le_left _ _).trans
    unfold height
    linarith
  · rw [min_eq_right h] at hc
    apply (min_le_right _ _).trans
    unfold height
    linarith
theorem outer_exponent_identity (a₁ a₂ k V₁ V₂ : ℝ) :
    -a₁-a₂+k+((2*a₁-V₁)+(2*a₂-V₂))/2 = k-(V₁+V₂)/2 := by ring
theorem outer_profile_gain (A B : ℕ → ℝ) {c N Q : ℕ} {β d e : ℝ}
    (hQ : 0 < Q) (hw : c+Q ≤ N)
    (hc : min (A c) (B c) ≤ β)
    (hA : ∀ n ≤ c, -d ≤ A n) (hB : ∀ n ≤ c, -d ≤ B n)
    (htail : ∀ n, c ≤ n → n ≤ N → β-e ≤ min (A n) (B n)) :
    -A c-B c+min (height A 0 c) (height B 0 c)+
      ((2*A c-potential A c N Q)+(2*B c-potential B c N Q))/2 ≤
        -β+d+2*e := by
  rw [outer_exponent_identity]
  have hk := min_height_le A B c hc hA hB
  have hVA := potential_lower A hQ hw (fun n hcn hnN =>
    (htail n hcn hnN).trans (min_le_left _ _))
  have hVB := potential_lower B hQ hw (fun n hcn hnN =>
    (htail n hcn hnN).trans (min_le_right _ _))
  linarith
theorem parameter_loss_bound {β κ lam sig : ℝ}
    (hβ : 0 < β) (hκ : 0 < κ) (hκ1 : κ < 1)
    (_hlam : 0 ≤ lam) (hsig : 0 ≤ sig)
    (hsmall : 1000000*κ < β)
    (hratio : 10000000*(lam+sig)/κ < β/100) :
    500*κ + 1000000*(lam+sig)/κ + 4000*(lam+sig) + 5*lam < β/2 := by
  have hr := (div_lt_iff₀ hκ).mp hratio
  have hβκ : β*κ < β := by nlinarith
  have hsum : 1000000000*(lam+sig) < β := by nlinarith
  have hdiv : 1000000*(lam+sig)/κ < β/1000 := by
    apply (div_lt_iff₀ hκ).mpr
    nlinarith
  linarith
theorem entry_depth_bounds (B : ℕ → ℝ) {c N : ℕ} {β δ lam : ℝ}
    (hN : 0 < (N : ℝ)) (hδ : 0 < δ) (hβ : β = δ/10)
    (hlam : lam < δ/1000) (hlarge : 2 ≤ β*(N : ℝ))
    (_hcN : c < N) (hc : B c ≤ β) (hnext : β < B (c+1))
    (hlower : δ*((c : ℝ)/(N : ℝ))-5*lam ≤ B c)
    (hupper : B (c+1) ≤ ((c+1 : ℕ) : ℝ)/(N : ℝ)) :
    β*(N : ℝ)/2 ≤ (c : ℝ) ∧ (c : ℝ) < (N : ℝ)/4 := by
  have hlo : β*(N : ℝ) < (c : ℝ)+1 := by
    have hh := (lt_div_iff₀ hN).mp (hnext.trans_le hupper)
    simpa only [Nat.cast_add,Nat.cast_one] using hh
  have hratio : (c : ℝ)/(N : ℝ) < 1/4 := by nlinarith
  have hhi := (div_lt_iff₀ hN).mp hratio
  constructor <;> nlinarith
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
theorem exists_assembly_entry (A : Fin 2 → ℕ → ℝ) (N Q : ℕ)
    {d χ β ε : ℝ} (hd : 0 < d) (hχ : 0 < χ) (hβ : 0 < β)
    (hε : 0 ≤ ε) (hsmall : β + ε < χ / 4)
    (hN : 0 < N) (hlarge : 2 * d ≤ β * (N : ℝ))
    (hQ : 0 < Q) (hQsmall : 4 * Q ≤ N)
    (hzero : ∀ i, A i 0 = 0)
    (henvelope : ∀ i n, n ≤ N → χ * (n : ℝ) / N - ε ≤ A i n)
    (hlip : ∀ i m n, m ≤ N → n ≤ N →
      |A i n - A i m| ≤ d * |(n : ℝ) - m| / N) :
    ∃ c : ℕ, c < N ∧ β * N / (2 * d) ≤ (c : ℝ) ∧ (c : ℝ) < N / 4 ∧
      c + Q ≤ N ∧
      (∀ i n, c ≤ n → n ≤ N → β - d / N ≤ A i n) ∧
      min (PlanarFalconer.height (A 0) 0 c) (PlanarFalconer.height (A 1) 0 c) ≤ β + ε ∧
      (∀ i, 2 * β - 2 * d / N ≤ PlanarFalconer.potential (A i) c N Q) ∧
      -A 0 c - A 1 c +
        min (PlanarFalconer.height (A 0) 0 c) (PlanarFalconer.height (A 1) 0 c) +
        ((2 * A 0 c - PlanarFalconer.potential (A 0) c N Q) +
          (2 * A 1 c - PlanarFalconer.potential (A 1) c N Q)) / 2 ≤
          -β + ε + 2 * d / N := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  let B : ℕ → ℝ := fun n => min (A 0 n) (A 1 n)
  obtain ⟨c, hcN, hc, hlast⟩ := PlanarFalconer.exists_last_crossing B N β (by
    simp only [B, hzero, min_self]
    exact hβ.le)
  have hBN : β < B N := by
    have h0 := henvelope 0 N le_rfl
    have h1 := henvelope 1 N le_rfl
    have hdiv : χ * (N : ℝ) / N = χ := by field_simp
    rw [hdiv] at h0 h1
    exact lt_min (by linarith) (by linarith)
  have hstep (n : ℕ) (hn : n < N) : B (n+1) ≤ B n + d / N := by
    have hi (i : Fin 2) : A i (n+1) ≤ A i n + d / N := by
      have hh := hlip i n (n+1) hn.le (by omega)
      have heq : |((n+1 : ℕ) : ℝ) - n| = 1 := by
        rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, abs_one]
      rw [heq, mul_one] at hh
      linarith [(abs_le.mp hh).2]
    exact PlanarFalconer.min_step (A 0) (A 1) (hi 0) (hi 1)
  obtain ⟨hcN', htail⟩ := PlanarFalconer.last_crossing_tail B hcN hc hBN
    (div_nonneg hd.le hNr.le) hlast hstep
  have hlowall (i : Fin 2) (n : ℕ) (hn : n ≤ N) : -ε ≤ A i n := by
    have hh := henvelope i n hn
    have hp : 0 ≤ χ * (n : ℝ) / N := by positivity
    linarith
  have htail' (i : Fin 2) (n : ℕ) (hcn : c ≤ n) (hn : n ≤ N) :
      β - d / N ≤ A i n := by
    have hh := htail n hcn hn
    fin_cases i
    · exact hh.trans (min_le_left _ _)
    · exact hh.trans (min_le_right _ _)
  have hnext := hlast (c+1) (by omega) (by omega)
  have hu := hlip 0 0 (c+1) (Nat.zero_le N) (by omega)
  rw [hzero, sub_zero, Nat.cast_zero, sub_zero, abs_of_nonneg (show 0 ≤ ((c+1 : ℕ) : ℝ) from Nat.cast_nonneg _)] at hu
  have hnext0 : β < A 0 (c+1) := hnext.trans_le (min_le_left _ _)
  have hbound : β * (N : ℝ) < d * ((c+1 : ℕ) : ℝ) :=
    (lt_div_iff₀ hNr).mp (hnext0.trans_le (le_abs_self _ |>.trans hu))
  have hdepthlo : β * N / (2 * d) ≤ (c : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * d)).mpr
    push_cast at hbound
    nlinarith
  have henvmin : χ * (c : ℝ) / N - ε ≤ B c :=
    le_min (henvelope 0 c hcN) (henvelope 1 c hcN)
  have hdepthhi : (c : ℝ) < (N : ℝ) / 4 := by
    have hdiv : χ * (c : ℝ) / N < χ / 4 := by linarith
    have hm := (div_lt_iff₀ hNr).mp hdiv
    nlinarith
  have hwidth : c + Q ≤ N := by
    have hQreal : (4 : ℝ) * Q ≤ N := by exact_mod_cast hQsmall
    have hcQ : (c : ℝ) + Q ≤ N := by linarith
    exact_mod_cast hcQ
  have hcost := PlanarFalconer.min_height_le (A 0) (A 1) c hc
    (fun n hn => hlowall 0 n (hn.trans hcN))
    (fun n hn => hlowall 1 n (hn.trans hcN))
  have hpot (i : Fin 2) : 2 * β - 2 * d / N ≤ PlanarFalconer.potential (A i) c N Q := by
    have hh := PlanarFalconer.potential_lower (A i) hQ hwidth (htail' i)
    convert hh using 1 <;> (first | rfl | ring)
  refine ⟨c, hcN', hdepthlo, hdepthhi, hwidth, htail', hcost, hpot, ?_⟩
  have hg := PlanarFalconer.outer_profile_gain (A 0) (A 1) hQ hwidth hc
    (fun n hn => hlowall 0 n (hn.trans hcN))
    (fun n hn => hlowall 1 n (hn.trans hcN)) htail
  convert hg using 1 <;> (first | rfl | ring)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped BigOperators
theorem dyadic_rpow_change_base {N : ℕ} (hN : 0 < N) (x : ℝ) :
    ((2 : ℝ)^N) ^ (x / (N : ℝ)) = (2 : ℝ)^x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem dyadic_power_rpow_as_R {N : ℕ} (hN : 0 < N) (n : ℕ) (s : ℝ) :
    ((2:ℝ)^n)^s = ((2:ℝ)^N)^(s*(n:ℝ)/N) := by
  rw [dyadic_rpow_change_base hN,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring
theorem angular_profile_power_weight (m : ℝ → ℝ) {N : ℕ} (hN : 0 < N)
    (s E : ℝ) {g h p : ℕ} (hgh : g ≤ h) (hhp : h ≤ p) :
    (((2:ℝ)^N)^(m p-m h+E)*((2:ℝ)^h)^s)/((2:ℝ)^p)^s ≤
      ((2:ℝ)^N)^(PlanarFalconer.height (fun n : ℕ => m n-s*(n:ℝ)/N) g p+E) := by
  have hp : 0 < (2:ℝ)^N := by positivity
  rw [dyadic_power_rpow_as_R hN h,dyadic_power_rpow_as_R hN p,
    ← Real.rpow_add hp,← Real.rpow_sub hp]
  apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
  have hh := PlanarFalconer.intervalMin_le (fun n : ℕ => m n-s*(n:ℝ)/N) hgh hhp
  dsimp only [PlanarFalconer.height]
  linarith
theorem angular_profile_power_sum (m : ℝ → ℝ) {N : ℕ} (hN : 0 < N)
    (s E : ℝ) {g p : ℕ} (hgp : g ≤ p) :
    ((((2:ℝ)^N)^(m p-m g+E)*((2:ℝ)^g)^s +
      ∑ j ∈ Finset.range (p-g),
        ((2:ℝ)^N)^(m p-m (g+j)+E)*((2:ℝ)^(g+j+1))^s))/((2:ℝ)^p)^s ≤
      (1+(2:ℝ)^s*(p-g:ℕ))*
        ((2:ℝ)^N)^(PlanarFalconer.height (fun n : ℕ => m n-s*(n:ℝ)/N) g p+E) := by
  let Z := ((2:ℝ)^N)^(PlanarFalconer.height (fun n : ℕ => m n-s*(n:ℝ)/N) g p+E)
  rw [add_div,Finset.sum_div]
  have hbase := angular_profile_power_weight m hN s E (g := g) le_rfl hgp
  have hsum : (∑ j ∈ Finset.range (p-g),
      (((2:ℝ)^N)^(m p-m (g+j)+E)*((2:ℝ)^(g+j+1))^s)/((2:ℝ)^p)^s) ≤
        (p-g:ℕ)*((2:ℝ)^s*Z) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (p-g), ((2:ℝ)^s*Z) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have hh := angular_profile_power_weight m hN s E (g := g) (h := g+j) (p := p)
          (by omega) (by omega)
        simp only [Nat.cast_add] at hh
        rw [pow_succ,Real.mul_rpow (by positivity) (by positivity)]
        have he : (((2:ℝ)^N)^(m p-m (g+j)+E)*(((2:ℝ)^(g+j))^s*(2:ℝ)^s))/((2:ℝ)^p)^s =
            (2:ℝ)^s*((((2:ℝ)^N)^(m p-m (g+j)+E)*((2:ℝ)^(g+j))^s)/((2:ℝ)^p)^s) := by ring
        rw [he]
        exact mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by simp
  change _ ≤ (1+(2:ℝ)^s*(p-g:ℕ))*Z
  change _ ≤ Z at hbase
  nlinarith
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}
theorem profileDrop_nonneg (m : ℝ → ℝ) (N : ℕ) (s : ℝ) {p t : ℕ} (hpt : p ≤ t) :
    0 ≤ profileDrop m N s p t := by
  exact sub_nonneg.mpr (PlanarFalconer.intervalMin_le _ le_rfl hpt)
theorem profile_drop_weight (m : ℝ → ℝ) {N : ℕ} (hN : 0 < N) (s E : ℝ)
    {p n t : ℕ} (hpn : p ≤ n) (hnt : n ≤ t) :
    ((2:ℝ)^N)^(m p-m n+E) ≤
      ((2:ℝ)^N)^(profileDrop m N s p t+E)*(1/(2:ℝ)^(n-p))^s := by
  have hR : 0 < (2:ℝ)^N := by positivity
  have hd : (1/(2:ℝ)^(n-p))^s = ((2:ℝ)^N)^(-s*(n-p:ℕ)/N) := by
    rw [one_div,Real.inv_rpow (by positivity),dyadic_power_rpow_as_R hN,
      ← Real.rpow_neg hR.le]
    congr 1
    ring
  rw [hd,← Real.rpow_add hR]
  apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
  have hh := PlanarFalconer.intervalMin_le (fun k : ℕ => m k-s*(k:ℝ)/N) hpn hnt
  dsimp only [profileDrop]
  rw [Nat.cast_sub hpn]
  calc
    m p-m n+E ≤ m p-(PlanarFalconer.intervalMin
      (fun k : ℕ => m k-s*(k:ℝ)/N) p t+s*(n:ℝ)/N)+E := by linarith
    _ = _ := by ring
theorem sourceClass_conditional_frostman (Q : DyadicCube d) (hQ : Q.side = 1)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {lam s : ℝ} (hs : 0 ≤ s) (hwidth : (B:ℝ) ≤ lam*(N:ℝ))
    (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p₀ : CellPath d} (hp₀ : p₀ ∈ regularizationLeaves Q μ N)
    {p t : ℕ} (hpt : p ≤ t) (htN : t ≤ N) {P : CellPath d} (hP : P.length = p)
    (hPpos : 0 < sourceClass Q μ N B p₀ (Q.descendant P).carrier) :
    ∀ x : Space d, ∀ r : ℝ, 1/(2:ℝ)^(t-p) ≤ r → r ≤ 1 →
      (Measure.map (cellScaleMap p (Q.descendant P).center)
        (ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier)) (ball x r) ≤
      ENNReal.ofReal ((((2*Nat.ceil (2+4*Real.sqrt d)+1)^d:ℕ):ℝ)*(2:ℝ)^s*
        ((2:ℝ)^N)^(profileDrop (sourceProfile Q μ N B p₀) N s p t+2*((d:ℝ)+1)*lam)*r^s) := by
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  let α := Measure.map (cellScaleMap p (Q.descendant P).center)
    (ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier)
  have : IsProbabilityMeasure (ProbabilityTheory.cond (sourceClass Q μ N B p₀)
      (Q.descendant P).carrier) := sourceClass_conditional_probability Q hside μ N B hp₀ P hPpos
  have : IsFiniteMeasure α := by dsimp [α]; infer_instance
  let m := sourceProfile Q μ N B p₀
  let E := 2*((d:ℝ)+1)*lam
  let D : ℝ := ((2*Nat.ceil (2+4*Real.sqrt d)+1)^d:ℕ)
  let R : ℝ := (2:ℝ)^N
  intro x r hr hr₁
  obtain ⟨j,hj,hrj,hjr⟩ := dyadic_radius_bracket hr hr₁
  have hn : p+j ≤ t := by omega
  have hball := sourceClass_rescaled_dyadic_ball Q hQ μ hN hB hwidth hlarge hp₀
    (Nat.le_add_right p j) (hn.trans htN) hP hPpos x (show (0:ℝ) ≤ 1 by norm_num)
  simp only [Nat.add_sub_cancel_left,mul_one] at hball
  have hmono : (α (ball x r)).toReal ≤ (α (ball x (1/(2:ℝ)^j))).toReal :=
    ENNReal.toReal_mono (measure_ne_top α _) (measure_mono (ball_subset_ball hrj))
  have hweight := profile_drop_weight m hN s E (Nat.le_add_right p j) hn
  simp only [Nat.add_sub_cancel_left] at hweight
  have hrpow : (1/(2:ℝ)^j)^s ≤ (2*r)^s :=
    Real.rpow_le_rpow (by positivity) hjr hs
  have hbound : (α (ball x r)).toReal ≤ D*(2:ℝ)^s*R^(profileDrop m N s p t+E)*r^s := by
    calc
      _ ≤ D*R^(m p-m ((p+j:ℕ):ℝ)+E) := hmono.trans hball
      _ ≤ D*(R^(profileDrop m N s p t+E)*(1/(2:ℝ)^j)^s) :=
        mul_le_mul_of_nonneg_left hweight (by dsimp [D]; positivity)
      _ ≤ D*(R^(profileDrop m N s p t+E)*(2*r)^s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow (by positivity))
          (by dsimp [D]; positivity)
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by linarith [hrj,hjr])]; ring
  change α (ball x r) ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top α _)]
  exact ENNReal.ofReal_le_ofReal hbound
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology
theorem compact_carried_probabilities (E : Set Plane) (hE : IsCompact E) :
    IsCompact {μ : ProbabilityMeasure Plane | (μ : Measure Plane) Eᶜ = 0} := by
  have compactBound := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (u := fun _ => 0) (K := fun _ => E) tendsto_const_nhds (fun _ => hE)
    (Or.inr monotone_const)
  simpa only [le_zero_iff, forall_const, ProbabilityMeasure.null_iff_toMeasure_null]
    using compactBound
theorem exists_carried_weak_subsequence (E : Set Plane) (hE : IsCompact E)
    (μ : ℕ → ProbabilityMeasure Plane) (hμ : ∀ K, (μ K : Measure Plane) Eᶜ = 0) :
    ∃ ζ : ProbabilityMeasure Plane, (ζ : Measure Plane) Eᶜ = 0 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 ζ) :=
  (compact_carried_probabilities E hE).tendsto_subseq hμ
theorem weak_limit_ball_bound (μ : ℕ → ProbabilityMeasure Plane)
    (ζ : ProbabilityMeasure Plane) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : Tendsto (μ ∘ φ) atTop (𝓝 ζ))
    (x : Plane) (r : ℝ) (B : ℝ≥0∞)
    (hbound : ∀ᶠ K in atTop, (μ K : Measure Plane) (ball x r) ≤ B) :
    (ζ : Measure Plane) (ball x r) ≤ B := by
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim (G := ball x r) isOpen_ball
  apply h.trans
  have hb := hφ.tendsto_atTop.eventually hbound
  exact (liminf_le_liminf hb).trans_eq (liminf_const B)
theorem frostman_of_eventual_ball_bounds (E : Set Plane) (hE : IsCompact E)
    (μ : ℕ → ProbabilityMeasure Plane) (hμ : ∀ K, (μ K : Measure Plane) Eᶜ = 0)
    (s C : ℝ)
    (hbound : ∀ x : Plane, ∀ r > 0, ∀ᶠ K in atTop,
      (μ K : Measure Plane) (ball x r) ≤ ENNReal.ofReal (C*r^s)) :
    ∃ ζ : ProbabilityMeasure Plane, (ζ : Measure Plane) Eᶜ = 0 ∧
      ∀ x : Plane, ∀ r > 0,
        (ζ : Measure Plane) (ball x r) ≤ ENNReal.ofReal (C*r^s) := by
  obtain ⟨ζ,hζ,φ,hφ,hlim⟩ := exists_carried_weak_subsequence E hE μ hμ
  exact ⟨ζ,hζ,fun x r hr => weak_limit_ball_bound μ ζ φ hφ hlim x r _ (hbound x r hr)⟩
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology
theorem exists_containing_square (E : Set Plane) (hE : IsCompact E) :
    ∃ Q : DyadicSquare, 0 < Q.side ∧ E ⊆ Q.carrier := by
  obtain ⟨R,hR,hbound⟩ := hE.isBounded.exists_pos_norm_lt
  refine ⟨⟨-R,-R,2*R⟩,by positivity,?_⟩
  intro z hz
  have h0 : |z 0| < R := (PiLp.norm_apply_le z 0).trans_lt (hbound z hz)
  have h1 : |z 1| < R := (PiLp.norm_apply_le z 1).trans_lt (hbound z hz)
  obtain ⟨h0l,h0r⟩ := abs_lt.mp h0
  obtain ⟨h1l,h1r⟩ := abs_lt.mp h1
  change -R ≤ z 0 ∧ z 0 < -R+2*R ∧ -R ≤ z 1 ∧ z 1 < -R+2*R
  exact ⟨h0l.le,by linarith,h1l.le,by linarith⟩
theorem exists_dyadic_scale {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (hrL : r ≤ L) :
    ∃ n : ℕ, r ≤ L/(2 : ℝ)^n ∧ L/(2 : ℝ)^n < 2*r := by
  obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one
    (div_pos hr hL) ((div_le_one hL).mpr hrL)
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 1)
  have hh := (div_le_iff₀ hL).mp hhi
  have hl := (lt_div_iff₀ hL).mp hlo
  simp only [div_pow, one_pow, pow_succ] at hh hl
  refine ⟨n,by simpa only [one_div, mul_comm, ← div_eq_mul_inv] using hh,?_⟩
  have heq : 1/(2 : ℝ)^n*(1/2)*L = (L/(2 : ℝ)^n)/2 := by ring
  rw [heq] at hl
  linarith
theorem eventual_ball_bounds_of_dyadic (Q : DyadicSquare) (hQ : 0 < Q.side)
    (s : ℝ) (hs : 0 < s) (c : ℝ) (hc : 0 < c)
    (μ : ℕ → ProbabilityMeasure Plane)
    (hcarry : ∀ K, (μ K : Measure Plane) Q.carrierᶜ = 0)
    (hb : ∀ K, ∀ p : List (Bool × Bool), p.length ≤ K →
      (μ K : Measure Plane) (Q.descendant p).carrier ≤
        ENNReal.ofReal (c⁻¹*(Q.descendant p).side^s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Plane, ∀ r > 0, ∀ᶠ K in atTop,
      (μ K : Measure Plane) (ball x r) ≤ ENNReal.ofReal (C*r^s) := by
  let C := max (16*c⁻¹*(2 : ℝ)^s) (Q.side^s)⁻¹
  have hside : 0 < Q.side^s := Real.rpow_pos_of_pos hQ s
  have hC : 0 < C := (inv_pos.mpr hside).trans_le (le_max_right _ _)
  refine ⟨C,hC,fun x r hr => ?_⟩
  by_cases hrQ : r ≤ Q.side
  · obtain ⟨n,hrn,hnr⟩ := exists_dyadic_scale hQ hr hrQ
    filter_upwards [eventually_ge_atTop n] with K hK
    have hball := dyadic_ball_measure_le Q hQ (μ K) (hcarry K) s c⁻¹
      (by positivity) n (fun p hp => hb K p (hp ▸ hK)) x hrn
    apply hball.trans (ENNReal.ofReal_le_ofReal ?_)
    have hp := Real.rpow_le_rpow (by positivity : 0 ≤ Q.side/(2 : ℝ)^n) hnr.le hs.le
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le] at hp
    calc
      16*c⁻¹*(Q.side/(2 : ℝ)^n)^s ≤ 16*c⁻¹*((2 : ℝ)^s*r^s) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (16*c⁻¹*(2 : ℝ)^s)*r^s := by ring
      _ ≤ C*r^s := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · apply Filter.Eventually.of_forall
    intro K
    have hpow := Real.rpow_le_rpow hQ.le (le_of_not_ge hrQ) hs.le
    have hlarge : 1 ≤ C*r^s := by
      calc
        1 = (Q.side^s)⁻¹ * Q.side^s := (inv_mul_cancel₀ hside.ne').symm
        _ ≤ (Q.side^s)⁻¹*r^s := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ C*r^s := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    calc
      (μ K : Measure Plane) (ball x r) ≤ (μ K : Measure Plane) univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
      _ ≤ ENNReal.ofReal (C*r^s) := by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hlarge
theorem frostman_probability (E : Set Plane) (hE : IsCompact E)
    {s : ℝ≥0} (hs : 0 < s) (hd : (s : ℝ≥0∞) < dimH E) :
    ∃ ζ : ProbabilityMeasure Plane, (ζ : Measure Plane) Eᶜ = 0 ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : Plane, ∀ r > 0,
        (ζ : Measure Plane) (ball x r) ≤ ENNReal.ofReal (C*r^(s : ℝ)) := by
  obtain ⟨Q,hQ,hEQ⟩ := exists_containing_square E hE
  obtain ⟨c,hc,μ,hμ⟩ := exists_dyadic_probability_sequence E hE hs hd Q hQ hEQ
  have hcarry : ∀ K, (μ K : Measure Plane) Q.carrierᶜ = 0 := fun K =>
    measure_mono_null (compl_subset_compl.mpr hEQ) (hμ K).1
  obtain ⟨C,hC,hball⟩ := eventual_ball_bounds_of_dyadic Q hQ s
    (by exact_mod_cast hs) c hc μ hcarry (fun K => (hμ K).2)
  obtain ⟨ζ,hζ,hbound⟩ := frostman_of_eventual_ball_bounds E hE μ (fun K => (hμ K).1) s C hball
  exact ⟨ζ,hζ,C,hC,hbound⟩
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology
theorem noAtoms_of_ball_bound (μ : Measure Plane) {s C : ℝ}
    (hs : 0 < s) (hb : BallBound μ s C) : NullSingletonClass μ := by
  constructor
  intro x
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (C*r^s)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun r : ℝ => ENNReal.ofReal (C*r^s)) := ENNReal.continuous_ofReal.comp
      (continuous_const.mul (Real.continuous_rpow_const hs.le))
    simpa [Real.zero_rpow hs.ne'] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  apply le_antisymm _ bot_le
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (measure_mono (singleton_subset_iff.mpr (mem_ball_self hr))).trans (hb x r hr)
theorem energyScale_pos (n : ℕ) : 0 < energyScale n := by
  unfold energyScale
  positivity
theorem riesz_kernel_majorant (x y : Plane) {u : ℝ} (hu : 0 < u) (hxy : x ≠ y) :
    (edist x y)^(-u) ≤ 1 + ∑' n : ℕ, energyMajorantTerm x u n y := by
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
    have hpoint : (edist x y)^(-u) ≤ energyMajorantTerm x u n y := by
      rw [heq, energyMajorantTerm, indicator_of_mem hball]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
        (div_pos (energyScale_pos n) (by norm_num)) hlo'.le (by linarith))
    rw [heq] at hpoint
    exact hpoint.trans ((ENNReal.le_tsum (f := fun index : ℕ =>
      energyMajorantTerm x u index y) n).trans (le_add_left le_rfl))
theorem energy_scale_identity (n : ℕ) (u s C : ℝ) :
    (energyScale n/2)^(-u) * (C*(2*energyScale n)^s) =
      ((1/2 : ℝ)^(-u)*C*2^s) * ((1/2 : ℝ)^(s-u))^n := by
  have ha : (0 : ℝ) < 1/2 := by norm_num
  have hn := energyScale_pos n
  have hadd : (energyScale n)^(-u)*(energyScale n)^s = (energyScale n)^(s-u) := by
    rw [← Real.rpow_add hn]
    congr 1
    ring
  have hpow : (energyScale n)^(s-u) = ((1/2 : ℝ)^(s-u))^n := by
    rw [energyScale, ← Real.rpow_natCast_mul ha.le, mul_comm,
      Real.rpow_mul_natCast ha.le]
  rw [show energyScale n/2 = energyScale n*(1/2) by ring,
    Real.mul_rpow hn.le ha.le,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hn.le]
  calc
    _ = ((1/2 : ℝ)^(-u)*C*2^s) * ((energyScale n)^(-u)*(energyScale n)^s) := by ring
    _ = _ := by rw [hadd,hpow]
theorem energy_term_integral_le (μ : Measure Plane) {s C : ℝ}
    (hb : BallBound μ s C) (x : Plane) (u : ℝ) (n : ℕ) :
    (∫⁻ y, energyMajorantTerm x u n y ∂μ) ≤
      ENNReal.ofReal ((1/2 : ℝ)^(-u)*C*2^s) *
        (ENNReal.ofReal ((1/2 : ℝ)^(s-u)))^n := by
  rw [energyMajorantTerm, lintegral_indicator_const measurableSet_ball]
  calc
    _ ≤ ENNReal.ofReal ((energyScale n/2)^(-u)) *
        ENNReal.ofReal (C*(2*energyScale n)^s) :=
      mul_le_mul_right (hb x _ (mul_pos (by norm_num) (energyScale_pos n))) _
    _ = ENNReal.ofReal (((1/2 : ℝ)^(-u)*C*2^s) * ((1/2 : ℝ)^(s-u))^n) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg
        (div_nonneg (energyScale_pos n).le (by norm_num)) _), energy_scale_identity]
    _ = _ := by
      rw [ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_pow (by positivity)]
theorem riesz_potential_uniform_bound (μ : Measure Plane) [IsFiniteMeasure μ]
    {s C u : ℝ} (hu : 0 < u) (hus : u < s) (hb : BallBound μ s C) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ x, rieszPotential μ u x ≤ B := by
  let := noAtoms_of_ball_bound μ (hu.trans hus) hb
  let a : ℝ≥0∞ := ENNReal.ofReal ((1/2 : ℝ)^(s-u))
  let D : ℝ≥0∞ := ENNReal.ofReal ((1/2 : ℝ)^(-u)*C*2^s)
  have ha : a < 1 := by
    exact ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hus))
  have hsum : (∑' n : ℕ, a^n) < ∞ := tsum_geometric_lt_top.mpr ha
  refine ⟨μ univ + D * ∑' n : ℕ, a^n,
    ENNReal.add_lt_top.mpr ⟨measure_lt_top μ univ,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsum⟩,?_⟩
  intro x
  have hm (n : ℕ) : Measurable (energyMajorantTerm x u n) :=
    measurable_const.indicator measurableSet_ball
  have hxy : ∀ᵐ y ∂μ, x ≠ y := by
    rw [ae_iff]
    simp
  calc
    rieszPotential μ u x ≤ ∫⁻ y, 1 + ∑' n : ℕ, energyMajorantTerm x u n y ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hxy] with y hy
      exact riesz_kernel_majorant x y hu hy
    _ = μ univ + ∑' n : ℕ, ∫⁻ y, energyMajorantTerm x u n y ∂μ := by
      rw [lintegral_add_left measurable_const, lintegral_tsum (fun n => (hm n).aemeasurable)]
      simp
    _ ≤ μ univ + ∑' n : ℕ, D*a^n :=
      add_le_add_right (ENNReal.tsum_le_tsum (fun n => energy_term_integral_le μ hb x u n)) _
    _ = _ := by rw [ENNReal.tsum_mul_left]
theorem rieszEnergy_lt_top_of_ball_bound (μ : Measure Plane) [IsFiniteMeasure μ]
    {s C u : ℝ} (hu : 0 < u) (hus : u < s) (hb : BallBound μ s C) :
    rieszEnergy μ u < ∞ := by
  obtain ⟨B,hB,hpot⟩ := riesz_potential_uniform_bound μ hu hus hb
  calc
    rieszEnergy μ u ≤ ∫⁻ _ : Plane, B ∂μ := lintegral_mono hpot
    _ = B * μ univ := lintegral_const B
    _ < ∞ := ENNReal.mul_lt_top hB (measure_lt_top μ univ)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal NNReal
theorem inverse_power_gaussian_integral {d u k : ℝ}
    (hd : 0 < d) (hu : 0 < u) (hk : 0 < k) :
    d^(-u) = k^(u/2) / Real.Gamma (u/2) *
      ∫ a : ℝ in Ioi 0, a^(u/2-1) * Real.exp (-(k*a*d^2)) := by
  have hg : 0 < Real.Gamma (u/2) := Real.Gamma_pos_of_pos (by positivity)
  have hdu : 0 < d^u := Real.rpow_pos_of_pos hd _
  have hku : 0 < k^(u/2) := Real.rpow_pos_of_pos hk _
  have hp : (d^2)^(u/2) = d^u := by
    rw [← Real.rpow_natCast_mul hd.le]
    congr 1
    ring
  have hi := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (by positivity : 0 < u/2) (mul_pos hk (sq_pos_of_pos hd))
  have he : (fun a : ℝ => a^(u/2-1)*Real.exp (-(k*a*d^2))) =
      (fun a : ℝ => a^(u/2-1)*Real.exp (-((k*d^2)*a))) := by
    funext a
    congr 2
    ring
  rw [he,hi,Real.div_rpow (by norm_num) (mul_nonneg hk.le (sq_nonneg d)),
    Real.one_rpow,Real.mul_rpow hk.le (sq_nonneg d),hp,Real.rpow_neg hd.le]
  field_simp [hg.ne', hdu.ne', hku.ne']
theorem source_inverse_power_gaussian_integral {d u : ℝ} (hd : 0 < d) (hu : 0 < u) :
    d^(-u) = Real.pi^(u/2) / Real.Gamma (u/2) *
      ∫ a : ℝ in Ioi 0, a^(u/2-1) * Real.exp (-(Real.pi*a*d^2)) :=
  inverse_power_gaussian_integral hd hu Real.pi_pos
theorem gaussian_mixture_integrable {d u k : ℝ}
    (hd : 0 < d) (hu : 0 < u) (hk : 0 < k) :
    IntegrableOn (fun a : ℝ => a^(u/2-1)*Real.exp (-(k*a*d^2))) (Ioi 0) volume := by
  by_contra h
  have hi := inverse_power_gaussian_integral hd hu hk
  rw [integral_undef h,mul_zero] at hi
  exact (Real.rpow_pos_of_pos hd (-u)).ne' hi
theorem rieszEnergy_eq_prod (μ : Measure Plane) [SFinite μ] (u : ℝ) :
    rieszEnergy μ u = ∫⁻ z : Plane × Plane, (edist z.1 z.2)^(-u) ∂μ.prod μ := by
  unfold rieszEnergy rieszPotential
  exact lintegral_lintegral (by fun_prop)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory ComplexConjugate
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
theorem sourceFourier_integral_swap (μ : Measure V) [IsFiniteMeasure μ]
    (f : V → ℂ) (hf : Integrable f) :
    (∫ ξ, f ξ * sourceFourier μ ξ) = ∫ x, 𝓕 f x ∂μ := by
  have hi : Integrable (fun z : V × V =>
      f z.1 * Complex.exp (⟪z.2, (-(2*Real.pi)) • z.1⟫ * Complex.I))
      (volume.prod μ) := by
    apply (hf.norm.comp_fst μ).mono
    · exact hf.aestronglyMeasurable.comp_fst.mul (by fun_prop)
    · filter_upwards with z
      simp [Complex.norm_exp]
  simp only [sourceFourier, charFun_apply, ← integral_const_mul]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [inner_smul_right, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat, smul_eq_mul, real_inner_comm x ξ]
  ring_nf
theorem sourceFourier_difference (μ : Measure V) [IsFiniteMeasure μ] (ξ : V) :
    sourceFourier (μ ∗ μ.map (fun x => -x)) ξ = (‖sourceFourier μ ξ‖^2 : ℂ) := by
  have hr := charFun_map_smul (μ := μ) (-1 : ℝ) ((-(2*Real.pi)) • ξ)
  simp only [neg_one_smul, charFun_neg] at hr
  rw [sourceFourier, charFun_conv, hr, Complex.mul_conj]
  exact_mod_cast Complex.normSq_eq_norm_sq _
theorem source_gaussian_fourier {b : ℝ} (hb : 0 < b) (x : V) :
    𝓕 (fun ξ : V => (Real.exp (-b * ‖ξ‖^2) : ℂ)) x =
      ((Real.pi / b)^(Module.finrank ℝ V / 2 : ℝ) *
        Real.exp (-(Real.pi^2 / b) * ‖x‖^2) : ℝ) := by
  have he : (fun ξ : V => (Real.exp (-b * ‖ξ‖^2) : ℂ)) =
      (fun ξ : V => Complex.exp (-(b : ℂ) * ‖ξ‖^2)) := by
    funext ξ
    push_cast
    rfl
  rw [he, fourier_gaussian_innerProductSpace (b := (b : ℂ)) hb,
    Complex.ofReal_mul, ← Complex.ofReal_div,
    Complex.ofReal_cpow (by positivity)]
  push_cast
  congr 1
  congr 1
  ring
theorem gaussian_lebesgue_square (μ : Measure V) [IsFiniteMeasure μ]
    {b : ℝ} (hb : 0 < b) :
    (∫ ξ : V, Real.exp (-b * ‖ξ‖^2) * ‖sourceFourier μ ξ‖^2) =
      (Real.pi/b)^(Module.finrank ℝ V / 2 : ℝ) *
        ∫ x, ∫ y, Real.exp (-(Real.pi^2/b) * ‖x-y‖^2) ∂μ ∂μ := by
  let ρ := μ ∗ μ.map (fun x => -x)
  have hf : Integrable (fun ξ : V => (Real.exp (-b * ‖ξ‖^2) : ℂ)) :=
    (gaussian_lebesgue_integrable (V := V) hb).ofReal
  have h := sourceFourier_integral_swap ρ _ hf
  simp only [ρ, sourceFourier_difference, source_gaussian_fourier hb] at h
  have hconv : (∫ z : V, Real.exp (-(Real.pi^2/b) * ‖z‖^2) ∂ρ) =
      ∫ x, ∫ y, Real.exp (-(Real.pi^2/b) * ‖x-y‖^2) ∂μ ∂μ := by
    rw [show ρ = μ ∗ μ.map (fun x => -x) from rfl, integral_conv]
    · apply integral_congr_ae
      filter_upwards with x
      rw [integral_map (by fun_prop) (by fun_prop)]
      simp only [sub_eq_add_neg]
    · apply (integrable_const (1 : ℝ)).mono (by fun_prop)
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_one]
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg (sq_nonneg _) hb.le)) (sq_nonneg _)
  have hc : (∫ ξ : V, (Real.exp (-b * ‖ξ‖^2) * ‖sourceFourier μ ξ‖^2 : ℝ)) =
      ∫ x, (Real.pi/b)^(Module.finrank ℝ V / 2 : ℝ) *
        Real.exp (-(Real.pi^2/b) * ‖x‖^2) ∂ρ := by
    apply Complex.ofReal_injective
    simpa only [← Complex.ofReal_pow, ← Complex.ofReal_mul, integral_complex_ofReal] using h
  rw [hc, integral_const_mul, hconv]
theorem source_scaled_gaussian_identity (μ : Measure V) [IsFiniteMeasure μ]
    {a : ℝ} (ha : 0 < a) :
    (∫ x, ∫ y, Real.exp (-(Real.pi*a*‖x-y‖^2)) ∂μ ∂μ) =
      a^(-(Module.finrank ℝ V : ℝ)/2) *
        ∫ ξ : V, Real.exp (-Real.pi*‖ξ‖^2/a) * ‖sourceFourier μ ξ‖^2 := by
  have h := gaussian_lebesgue_square μ (div_pos Real.pi_pos ha)
  have h₁ : Real.pi / (Real.pi/a) = a := by field_simp
  have h₂ : Real.pi^2 / (Real.pi/a) = Real.pi*a := by field_simp
  rw [h₁,h₂] at h
  have he : (fun ξ : V => Real.exp (-(Real.pi/a)*‖ξ‖^2)*‖sourceFourier μ ξ‖^2) =
      (fun ξ : V => Real.exp (-Real.pi*‖ξ‖^2/a)*‖sourceFourier μ ξ‖^2) := by
    funext ξ
    congr 2
    ring
  rw [he] at h
  rw [h, neg_div, Real.rpow_neg ha.le, ← mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos ha _).ne', one_mul]
  simp only [neg_mul, mul_assoc]
theorem gaussian_sourceFourier_integrable (μ : Measure V) [IsFiniteMeasure μ]
    {b : ℝ} (hb : 0 < b) :
    Integrable (fun ξ : V => Real.exp (-b*‖ξ‖^2)*‖sourceFourier μ ξ‖^2) := by
  apply ((gaussian_lebesgue_integrable (V := V) hb).mul_const ((μ.real univ)^2)).mono
  · unfold sourceFourier
    fun_prop
  · filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le _) 2
theorem source_scaled_gaussian_lintegral (μ : Measure V) [IsFiniteMeasure μ]
    {a : ℝ} (ha : 0 < a) :
    (∫⁻ z : V × V, ENNReal.ofReal (Real.exp (-(Real.pi*a*‖z.1-z.2‖^2))) ∂μ.prod μ) =
      ENNReal.ofReal (a^(-(Module.finrank ℝ V : ℝ)/2)) *
        ∫⁻ ξ : V, ENNReal.ofReal (Real.exp (-Real.pi*‖ξ‖^2/a)) *
          ENNReal.ofReal (‖sourceFourier μ ξ‖^2) := by
  have hi : Integrable (fun z : V × V => Real.exp (-(Real.pi*a*‖z.1-z.2‖^2)))
      (μ.prod μ) := by
    apply (integrable_const (1 : ℝ)).mono (by fun_prop)
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_one]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hf : Integrable (fun ξ : V => Real.exp (-Real.pi*‖ξ‖^2/a)*‖sourceFourier μ ξ‖^2) := by
    convert gaussian_sourceFourier_integrable μ (div_pos Real.pi_pos ha) using 1
    funext ξ
    congr 2
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hi (by filter_upwards with z; positivity),
    integral_prod _ hi, source_scaled_gaussian_identity μ ha,
    ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hf (by filter_upwards with ξ; positivity)]
  congr 1
  apply lintegral_congr
  intro ξ
  exact ENNReal.ofReal_mul (Real.exp_pos _).le
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal NNReal
theorem gaussianBallConstant_summable (k : ℕ) :
    Summable (fun n : ℕ => Real.exp (-(n:ℝ))*((n:ℝ)+1)^k) := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_pow_mul_exp_neg_nat_mul k (r := 1) zero_lt_one)
  have he (n : ℕ) : Real.exp (-(n:ℝ))*((n:ℝ)+1)^k =
      Real.exp 1 * (((n+1:ℕ):ℝ)^k*Real.exp (-1*((n+1:ℕ):ℝ))) := by
    have he' : Real.exp 1*Real.exp (-1*((n+1:ℕ):ℝ)) = Real.exp (-(n:ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [← he']
    push_cast
    ring
  simpa only [he] using h.mul_left (Real.exp 1)
theorem gaussianBallConstant_nonneg (k : ℕ) : 0 ≤ gaussianBallConstant k :=
  tsum_nonneg (fun n => by positivity)
variable {X : Type} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
omit [MeasurableSpace X] [BorelSpace X] in
theorem gaussian_pointwise_majorant {B : ℝ} (hB : 0 < B) (x y : X) :
    ENNReal.ofReal (Real.exp (-(B*dist x y)^2)) ≤
      ∑' n : ℕ, gaussianMassTerm x B n y := by
  let n := Nat.floor (B*dist x y)
  have hn : (n:ℝ) ≤ B*dist x y := Nat.floor_le (by positivity)
  have hn' : B*dist x y < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hball : y ∈ ball x (((n:ℝ)+1)/B) := by
    rw [mem_ball,dist_comm,lt_div_iff₀ hB]
    simpa only [mul_comm] using hn'
  have hsq : (n:ℝ) ≤ (n:ℝ)^2 := by
    have hh : n ≤ n^2 := by nlinarith
    exact_mod_cast hh
  have hle : Real.exp (-(B*dist x y)^2) ≤ Real.exp (-(n:ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (B*dist x y-(n:ℝ))]
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-(n:ℝ))) := ENNReal.ofReal_le_ofReal hle
    _ = gaussianMassTerm x B n y := by
      rw [gaussianMassTerm,indicator_of_mem hball]
    _ ≤ _ := ENNReal.le_tsum (f := fun j => gaussianMassTerm x B j y) n
theorem gaussian_mass_bound (μ : Measure X) {B K s : ℝ} {k : ℕ}
    (hB : 0 < B) (hK : 0 ≤ K) (hsk : s ≤ k)
    (hb : ∀ x : X, ∀ r : ℝ, 1/B ≤ r → μ (ball x r) ≤ ENNReal.ofReal (K*r^s))
    (x : X) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (-(B*dist x y)^2)) ∂μ) ≤
      ENNReal.ofReal (K*(1/B)^s*gaussianBallConstant k) := by
  have hterm (n : ℕ) : (∫⁻ y, gaussianMassTerm x B n y ∂μ) ≤
      ENNReal.ofReal (K*(1/B)^s) *
        ENNReal.ofReal (Real.exp (-(n:ℝ))*((n:ℝ)+1)^k) := by
    rw [gaussianMassTerm,lintegral_indicator_const measurableSet_ball]
    have hr : 1/B ≤ ((n:ℝ)+1)/B := by
      exact (div_le_div_iff_of_pos_right hB).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hp : (((n:ℝ)+1)/B)^s ≤ (1/B)^s*((n:ℝ)+1)^k := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hB.le),one_div]
      have hh : ((n:ℝ)+1)^s ≤ ((n:ℝ)+1)^(k:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hsk
      rw [Real.rpow_natCast] at hh
      nlinarith [Real.rpow_nonneg (inv_nonneg.mpr hB.le) s]
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-(n:ℝ)))*ENNReal.ofReal (K*(((n:ℝ)+1)/B)^s) :=
        mul_le_mul_right (hb x _ hr) _
      _ ≤ ENNReal.ofReal (Real.exp (-(n:ℝ)))*
          ENNReal.ofReal (K*((1/B)^s*((n:ℝ)+1)^k)) := by
        gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  calc
    _ ≤ ∫⁻ y, ∑' n : ℕ, gaussianMassTerm x B n y ∂μ :=
      lintegral_mono (gaussian_pointwise_majorant hB x)
    _ = ∑' n : ℕ, ∫⁻ y, gaussianMassTerm x B n y ∂μ :=
      lintegral_tsum (fun n => (measurable_const.indicator measurableSet_ball).aemeasurable)
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (K*(1/B)^s)*
        ENNReal.ofReal (Real.exp (-(n:ℝ))*((n:ℝ)+1)^k) := ENNReal.tsum_le_tsum hterm
    _ = _ := by
      rw [ENNReal.tsum_mul_left,← ENNReal.ofReal_tsum_of_nonneg
        (fun n : ℕ => by positivity) (gaussianBallConstant_summable k),
        ← ENNReal.ofReal_mul (by positivity)]
      rfl
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace
variable {d : ℕ}
theorem gaussian_mass_bound_real (μ : Measure (Space d)) {B K s : ℝ} {k : ℕ}
    (hB : 0 < B) (hK : 0 ≤ K) (hsk : s ≤ k)
    (hb : ∀ x : Space d, ∀ r : ℝ, 1/B ≤ r →
      μ (ball x r) ≤ ENNReal.ofReal (K*r^s)) (x : Space d) :
    (∫ y, Real.exp (-(B*dist x y)^2) ∂μ) ≤ K*(1/B)^s*gaussianBallConstant k := by
  rw [integral_eq_lintegral_of_nonneg_ae (by filter_upwards with y; positivity)
    (by fun_prop)]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (gaussian_mass_bound μ hB hK hsk hb x)
  rwa [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hK (by positivity))
    (gaussianBallConstant_nonneg k))] at h
theorem gaussian_energy_bound (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {B K s : ℝ} {k : ℕ} (hB : 0 < B) (hK : 0 ≤ K) (hsk : s ≤ k)
    (hb : ∀ x : Space d, ∀ r : ℝ, 1/B ≤ r →
      μ (ball x r) ≤ ENNReal.ofReal (K*r^s)) :
    (∫ x, ∫ y, Real.exp (-(B*dist x y)^2) ∂μ ∂μ) ≤
      μ.real univ*(K*(1/B)^s*gaussianBallConstant k) := by
  have hi : Integrable (fun z : Space d × Space d =>
      Real.exp (-(B*dist z.1 z.2)^2)) (μ.prod μ) := by
    apply (integrable_const (1:ℝ)).mono (by fun_prop)
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),norm_one]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  calc
    _ ≤ ∫ _ : Space d, K*(1/B)^s*gaussianBallConstant k ∂μ :=
      integral_mono hi.integral_prod_left (integrable_const _)
        (gaussian_mass_bound_real μ hB hK hsk hb)
    _ = _ := by rw [integral_const,smul_eq_mul]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem gaussian_localization_pointwise {B : ℝ} (hB : 1 ≤ B) (u v : Space d)
    (hv : ‖v‖ ≤ 2*B) :
    Real.exp (-2*(dist u v)^2) ≤
      (Real.exp 1*Real.exp (-‖u‖^2/(16*B^2)))*Real.exp (-(dist u v)^2) := by
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have htri : ‖u‖ ≤ dist u v+‖v‖ := by
    simpa only [dist_zero_right] using dist_triangle u v 0
  have hsq : ‖u‖^2 ≤ 2*(dist u v)^2+8*B^2 := by
    have hsum : ‖u‖ ≤ dist u v+2*B := htri.trans (by linarith)
    have ha := sq_nonneg (dist u v-2*B)
    have hb := mul_nonneg (sub_nonneg.mpr hsum) (show 0 ≤ dist u v+2*B+‖u‖ by positivity)
    nlinarith
  have hnum : ‖u‖^2 ≤ (16*B^2)*((dist u v)^2+1) := by
    have hbase : 1 ≤ B^2 := by nlinarith
    have hh := mul_nonneg (show 0 ≤ 16*B^2-2 by linarith) (sq_nonneg (dist u v))
    nlinarith
  have hdiv : ‖u‖^2/(16*B^2) ≤ (dist u v)^2+1 :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith [hnum])
  rw [← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [neg_div]
  linarith
theorem gaussian_localized_mass (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    {B A q : ℝ} {k : ℕ} (hB : 1 ≤ B) (hA : 0 ≤ A) (hq : q ≤ k)
    (hsupport : ∀ᵐ v ∂ρ, ‖v‖ ≤ 2*B)
    (hball : ∀ x : Space d, ∀ r : ℝ, 1 ≤ r →
      ρ (ball x r) ≤ ENNReal.ofReal (A*r^q)) (u : Space d) :
    (∫ v, Real.exp (-2*(dist u v)^2) ∂ρ) ≤
      Real.exp 1*A*gaussianBallConstant k*Real.exp (-‖u‖^2/(16*B^2)) := by
  have hint (a : ℝ) (ha : 0 ≤ a) :
      Integrable (fun v => Real.exp (-a*(dist u v)^2)) ρ := by
    apply (integrable_const (1:ℝ)).mono (by fun_prop)
    filter_upwards with v
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),norm_one]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg _))
  have hpotential : (∫ v, Real.exp (-(dist u v)^2) ∂ρ) ≤ A*gaussianBallConstant k := by
    have h := gaussian_mass_bound_real ρ (B := 1) zero_lt_one hA hq
      (by simpa only [div_one] using hball) u
    simpa using h
  have h1 : Integrable (fun v => Real.exp (-(dist u v)^2)) ρ := by
    simpa only [neg_mul,one_mul] using hint 1 zero_le_one
  calc
    _ ≤ ∫ v, (Real.exp 1*Real.exp (-‖u‖^2/(16*B^2)))*
        Real.exp (-(dist u v)^2) ∂ρ := by
      apply integral_mono_ae (hint 2 (by norm_num))
        (h1.const_mul _)
      filter_upwards [hsupport] with v hv
      exact gaussian_localization_pointwise hB u v hv
    _ = (Real.exp 1*Real.exp (-‖u‖^2/(16*B^2)))*
        (∫ v, Real.exp (-(dist u v)^2) ∂ρ) := integral_const_mul _ _
    _ ≤ (Real.exp 1*Real.exp (-‖u‖^2/(16*B^2)))*(A*gaussianBallConstant k) :=
      mul_le_mul_of_nonneg_left hpotential (by positivity)
    _ = _ := by ring
end Falconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem lintegral_Ioi_inv (g : ℝ → ℝ≥0∞) :
    (∫⁻ t : ℝ in Ioi 0, g t) =
      ∫⁻ a : ℝ in Ioi 0, ENNReal.ofReal ((a^2)⁻¹) * g a⁻¹ := by
  have him : (fun a : ℝ => a⁻¹) '' Ioi 0 = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact (inv_pos.mpr (show 0 < a from ha) : 0 < a⁻¹)
    · intro ht
      exact ⟨t⁻¹, (show 0 < t⁻¹ from inv_pos.mpr ht), inv_inv t⟩
  have h := lintegral_image_eq_lintegral_abs_deriv_mul
    (f := fun a : ℝ => a⁻¹) (f' := fun a => -(a^2)⁻¹)
    measurableSet_Ioi
    (fun a ha => (hasDerivAt_inv (ne_of_gt ha)).hasDerivWithinAt)
    (fun a _ b _ hab => inv_injective hab) g
  rw [him] at h
  simpa only [abs_neg, abs_inv, abs_pow, sq_abs] using h
theorem inverse_mellin_power {a : ℝ} (ha : 0 < a) (v : ℝ) :
    (a^2)⁻¹ * (a⁻¹)^(v-1) = a^(-v-1) := by
  rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le,
    ← Real.rpow_two, ← Real.rpow_neg ha.le, ← Real.rpow_add ha]
  congr 1
  ring
theorem inverse_gaussian_mellin {v k : ℝ} (hv : 0 < v) (hk : 0 < k) :
    (∫⁻ a : ℝ in Ioi 0, ENNReal.ofReal (a^(-v-1)*Real.exp (-k/a))) =
      ENNReal.ofReal ((1/k)^v * Real.Gamma v) := by
  have hi : IntegrableOn (fun t : ℝ => t^(v-1)*Real.exp (-(k*t))) (Ioi 0) := by
    by_contra hn
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hv hk
    rw [integral_undef hn] at h
    exact (mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hk) v) (Real.Gamma_pos_of_pos hv)).ne' h.symm
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun t : ℝ => t^(v-1)*Real.exp (-(k*t))) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hv hk,
    ofReal_integral_eq_lintegral_ofReal hi hnon]
  conv_rhs => rw [lintegral_Ioi_inv]
  apply lintegral_congr_ae
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with a ha
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, inverse_mellin_power ha]
  congr 1
  congr 1
  ring_nf
theorem lintegral_Ioi_power_eq_top (v : ℝ) :
    (∫⁻ a : ℝ in Ioi 0, ENNReal.ofReal (a^v)) = ∞ := by
  by_contra hn
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun a : ℝ => a^v) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with a ha
    exact Real.rpow_nonneg ha.le _
  have hi := (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hnon).mp hn
  exact not_integrableOn_Ioi_rpow v hi
theorem source_kernel_gaussian_mixture_all {d u : ℝ} (hd : 0 ≤ d) (hu : 0 < u) :
    (ENNReal.ofReal d)^(-u) =
      ENNReal.ofReal (Real.pi^(u/2)/Real.Gamma (u/2)) *
        ∫⁻ a : ℝ in Ioi 0, ENNReal.ofReal (a^(u/2-1)) *
          ENNReal.ofReal (Real.exp (-(Real.pi*a*d^2))) := by
  rcases eq_or_lt_of_le hd with hzero | hpos
  · subst d
    simp only [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (neg_neg_of_pos hu),
      zero_pow (by norm_num : 2 ≠ 0), mul_zero, neg_zero, Real.exp_zero,
      ENNReal.ofReal_one, mul_one, lintegral_Ioi_power_eq_top]
    have hc : 0 < ENNReal.ofReal (Real.pi^(u/2)/Real.Gamma (u/2)) := by
      apply ENNReal.ofReal_pos.mpr
      exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith))
    exact (ENNReal.mul_top hc.ne').symm
  · have hi := gaussian_mixture_integrable hpos hu Real.pi_pos
    have hnon : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (fun a : ℝ => a^(u/2-1)*Real.exp (-(Real.pi*a*d^2))) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with a ha
      exact mul_nonneg (Real.rpow_nonneg ha.le _) (Real.exp_pos _).le
    rw [ENNReal.ofReal_rpow_of_pos hpos,
      source_inverse_power_gaussian_integral hpos hu, ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal hi hnon]
    congr 1
    apply lintegral_congr
    intro a
    exact ENNReal.ofReal_mul' (Real.exp_pos _).le
theorem source_mellin_coefficient {d : ℝ} (hd : 0 < d) (n u : ℝ) :
    (1/(Real.pi*d^2))^((n-u)/2) * Real.Gamma ((n-u)/2) =
      ((1/Real.pi)^((n-u)/2) * Real.Gamma ((n-u)/2)) * d^(u-n) := by
  have hp : (d^2)^((n-u)/2) = d^(n-u) := by
    rw [← Real.rpow_natCast_mul hd.le]
    congr 1
    ring
  rw [show 1/(Real.pi*d^2) = (1/Real.pi)*(d^2)⁻¹ by ring,
    Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity), hp,
    ← Real.rpow_neg hd.le]
  rw [show -(n-u) = u-n by ring]
  ring
theorem source_weight_gaussian_mixture {d : ℝ} (hd : 0 < d) {n u : ℝ} (hun : u < n) :
    (∫⁻ a : ℝ in Ioi 0, ENNReal.ofReal (a^(u/2-1)) *
      ENNReal.ofReal (a^(-n/2)) * ENNReal.ofReal (Real.exp (-Real.pi*d^2/a))) =
      ENNReal.ofReal ((1/Real.pi)^((n-u)/2) * Real.Gamma ((n-u)/2)) *
        ENNReal.ofReal (d^(u-n)) := by
  have h := inverse_gaussian_mellin (v := (n-u)/2) (k := Real.pi*d^2)
    (by linarith) (by positivity)
  rw [source_mellin_coefficient hd n u, ENNReal.ofReal_mul (by positivity)] at h
  rw [← h]
  apply lintegral_congr_ae
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with a ha
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _), ← Real.rpow_add ha,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)]
  congr 2
  · congr 1
    ring
  · congr 1
    ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
theorem sourceEnergyConstant_pos {n u : ℝ} (hu : 0 < u) (hun : u < n) :
    0 < sourceEnergyConstant n u := by
  unfold sourceEnergyConstant
  apply mul_pos
  · exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith))
  · exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by linarith))
theorem rieszEnergyOn_gaussian_mixture (μ : Measure V) [IsFiniteMeasure μ]
    {u : ℝ} (hu : 0 < u) :
    rieszEnergyOn μ u = ENNReal.ofReal (Real.pi^(u/2)/Real.Gamma (u/2)) *
      ∫⁻ a : ℝ in Ioi 0, ENNReal.ofReal (a^(u/2-1)) * gaussianQuadraticOn μ a := by
  let F : ℝ → V × V → ℝ≥0∞ := fun a z => ENNReal.ofReal (a^(u/2-1)) *
    ENNReal.ofReal (Real.exp (-(Real.pi*a*‖z.1-z.2‖^2)))
  calc
    rieszEnergyOn μ u = ∫⁻ z : V × V,
        ENNReal.ofReal (Real.pi^(u/2)/Real.Gamma (u/2)) *
          (∫⁻ a : ℝ in Ioi 0, F a z) ∂μ.prod μ := by
      apply lintegral_congr
      intro z
      rw [edist_dist, dist_eq_norm]
      exact source_kernel_gaussian_mixture_all (norm_nonneg _) hu
    _ = ENNReal.ofReal (Real.pi^(u/2)/Real.Gamma (u/2)) *
        ∫⁻ z : V × V, (∫⁻ a : ℝ in Ioi 0, F a z) ∂μ.prod μ :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.pi^(u/2)/Real.Gamma (u/2)) *
        ∫⁻ a : ℝ in Ioi 0, ∫⁻ z : V × V, F a z ∂μ.prod μ := by
      congr 1
      apply lintegral_lintegral_swap
      have hm : Measurable (fun z : (V × V) × ℝ => F z.2 z.1) := by
        dsimp [F]
        fun_prop
      exact hm.aemeasurable
    _ = _ := by
      congr 1
      apply lintegral_congr
      intro a
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
theorem source_fourier_energy_identity
    (μ : Measure V) [IsFiniteMeasure μ] {u : ℝ}
    (hu : 0 < u) (hun : u < Module.finrank ℝ V) :
    rieszEnergyOn μ u = ENNReal.ofReal (sourceEnergyConstant (Module.finrank ℝ V) u) *
      ∫⁻ ξ : V, ENNReal.ofReal (‖sourceFourier μ ξ‖^2) *
        ENNReal.ofReal (‖ξ‖^(u-Module.finrank ℝ V)) := by
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by exact_mod_cast hu.trans hun)
  let n : ℝ := Module.finrank ℝ V
  let A : ℝ → ℝ≥0∞ := fun a => ENNReal.ofReal (a^(u/2-1)) * ENNReal.ofReal (a^(-n/2))
  let G : ℝ → V → ℝ≥0∞ := fun a ξ =>
    ENNReal.ofReal (Real.exp (-Real.pi*‖ξ‖^2/a))
  let H : V → ℝ≥0∞ := fun ξ => ENNReal.ofReal (‖sourceFourier μ ξ‖^2)
  let D : ℝ≥0∞ := ENNReal.ofReal ((1/Real.pi)^((n-u)/2) * Real.Gamma ((n-u)/2))
  have hscale : (∫⁻ a : ℝ in Ioi 0, ENNReal.ofReal (a^(u/2-1)) * gaussianQuadraticOn μ a) =
      ∫⁻ a : ℝ in Ioi 0, ∫⁻ ξ : V, A a * G a ξ * H ξ := by
    apply lintegral_congr_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with a ha
    rw [gaussianQuadraticOn, source_scaled_gaussian_lintegral μ ha, ← mul_assoc]
    exact (lintegral_const_mul' _ _
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).symm.trans
        (lintegral_congr (fun ξ => by simp only [A,G,H,n,mul_assoc]))
  have hswap : (∫⁻ a : ℝ in Ioi 0, ∫⁻ ξ : V, A a * G a ξ * H ξ) =
      ∫⁻ ξ : V, ∫⁻ a : ℝ in Ioi 0, A a * G a ξ * H ξ := by
    apply lintegral_lintegral_swap
    have hm : Measurable (fun z : ℝ × V => A z.1 * G z.1 z.2 * H z.2) := by
      dsimp [A,G,H,sourceFourier]
      fun_prop
    exact hm.aemeasurable
  have hweight : (∫⁻ ξ : V, ∫⁻ a : ℝ in Ioi 0, A a * G a ξ * H ξ) =
      D * ∫⁻ ξ : V, H ξ * ENNReal.ofReal (‖ξ‖^(u-n)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    have hne : ∀ᵐ ξ : V ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with ξ hξ
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    change (∫⁻ a : ℝ in Ioi 0, ENNReal.ofReal (a^(u/2-1)) *
      ENNReal.ofReal (a^(-n/2)) * ENNReal.ofReal (Real.exp (-Real.pi*‖ξ‖^2/a))) * H ξ = _
    rw [source_weight_gaussian_mixture (norm_pos_iff.mpr hξ) hun]
    dsimp [D,n]
    ac_rfl
  rw [rieszEnergyOn_gaussian_mixture μ hu,hscale,hswap,hweight,← mul_assoc]
  rw [sourceEnergyConstant,ENNReal.ofReal_mul (by positivity)]
theorem rieszEnergyOn_plane (μ : Measure Plane) [IsFiniteMeasure μ] (u : ℝ) :
    rieszEnergyOn μ u = rieszEnergy μ u := (rieszEnergy_eq_prod μ u).symm
theorem planar_fourier_energy_identity (μ : Measure Plane) [IsFiniteMeasure μ]
    {u : ℝ} (hu : 0 < u) (hu2 : u < 2) :
    rieszEnergy μ u = ENNReal.ofReal (sourceEnergyConstant 2 u) *
      ∫⁻ ξ : Plane, ENNReal.ofReal (‖sourceFourier μ ξ‖^2) *
        ENNReal.ofReal (‖ξ‖^(u-2)) := by
  have hn : Module.finrank ℝ Plane = 2 := by simp [Plane]
  have h := source_fourier_energy_identity μ hu (by simpa [hn] using hu2)
  simpa only [hn, Nat.cast_ofNat, rieszEnergyOn_plane] using h
theorem line_fourier_energy_identity (μ : Measure ℝ) [IsFiniteMeasure μ]
    {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    rieszEnergyOn μ u = ENNReal.ofReal (sourceEnergyConstant 1 u) *
      ∫⁻ ξ : ℝ, ENNReal.ofReal (‖sourceFourier μ ξ‖^2) *
        ENNReal.ofReal (|ξ|^(u-1)) := by
  simpa using source_fourier_energy_identity μ hu (by simpa using hu1)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem sine_power_domination {v x : ℝ} (hv : 0 < v) (hx : |x| ≤ Real.pi/2) :
    ‖|Real.sin x|^(-v)‖ ≤ (2/Real.pi)^(-v) * |x|^(-v) := by
  by_cases hz : x = 0
  · subst x
    simp [Real.zero_rpow (neg_ne_zero.mpr hv.ne')]
  · have hxpos : 0 < |x| := abs_pos.mpr hz
    have hc : 0 < 2/Real.pi := by positivity
    have hs := Real.mul_abs_le_abs_sin hx
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    calc
      |Real.sin x|^(-v) ≤ ((2/Real.pi)*|x|)^(-v) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hc hxpos) hs (by linarith)
      _ = _ := Real.mul_rpow hc.le hxpos.le
theorem intervalIntegrable_sine_power {v : ℝ} (hv : 0 < v) (hv1 : v < 1)
    (a b : ℝ) : IntervalIntegrable (fun θ : ℝ => |Real.sin θ|^(-v)) volume a b := by
  have hi : IntegrableOn (fun θ : ℝ => |Real.sin θ|^(-v)) (ball 0 (Real.pi/2)) := by
    apply integrableOn_ball_of_norm_le_rpow (by simp) (by simpa using hv1)
      (C := (2/Real.pi)^(-v))
    · filter_upwards [self_mem_ae_restrict measurableSet_ball] with x hx
      rw [mem_ball_zero_iff] at hx
      simpa only [Real.norm_eq_abs] using sine_power_domination hv hx.le
    · have hm : Measurable (fun θ : ℝ => |Real.sin θ|^(-v)) := by fun_prop
      exact hm.aestronglyMeasurable
  have hj : IntervalIntegrable (fun θ : ℝ => |Real.sin θ|^(-v)) volume
      (-Real.pi/2) (Real.pi/2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])]
    simpa only [Real.ball_eq_Ioo, zero_sub, zero_add, neg_div] using hi
  have hp : Function.Periodic (fun θ : ℝ => |Real.sin θ|^(-v)) Real.pi := by
    intro θ
    simp
  apply hp.intervalIntegrable Real.pi_ne_zero (t := -Real.pi/2) _ a b
  simpa only [show -Real.pi / 2 + Real.pi = Real.pi / 2 by ring] using hj
theorem sine_ne_zero_ae : ∀ᵐ θ : ℝ ∂volume, Real.sin θ ≠ 0 := by
  have he : {θ : ℝ | Real.sin θ = 0} = range (fun n : ℤ => (n : ℝ)*Real.pi) := by
    ext θ
    simp only [mem_ofPred_eq,mem_range,Real.sin_eq_zero_iff]
  rw [ae_iff]
  simp only [not_not]
  change volume {θ : ℝ | Real.sin θ = 0} = 0
  rw [he]
  exact (countable_range _).measure_zero volume
theorem sineKernel_lintegral_eq {v : ℝ} (hv : 0 < v) (hv1 : v < 1) (a b : ℝ) :
    (∫⁻ θ : ℝ in Ioc a b, sineKernel v θ) =
      ENNReal.ofReal (∫ θ : ℝ in Ioc a b, |Real.sin θ|^(-v)) := by
  rw [ofReal_integral_eq_lintegral_ofReal (intervalIntegrable_sine_power hv hv1 a b).1
    (Filter.Eventually.of_forall (fun θ => Real.rpow_nonneg (abs_nonneg _) _))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae sine_ne_zero_ae] with θ hθ
  exact ENNReal.ofReal_rpow_of_pos (abs_pos.mpr hθ)
theorem sineKernel_lintegral_lt_top {v : ℝ} (hv : 0 < v) (hv1 : v < 1) (a b : ℝ) :
    (∫⁻ θ : ℝ in Ioc a b, sineKernel v θ) < ∞ := by
  rw [sineKernel_lintegral_eq hv hv1]
  exact ENNReal.ofReal_lt_top
theorem one_le_sineKernel {v : ℝ} (hv : 0 ≤ v) (θ : ℝ) : 1 ≤ sineKernel v θ := by
  have hbase : ENNReal.ofReal |Real.sin θ| ≤ 1 := by
    exact ENNReal.ofReal_le_one.mpr (Real.abs_sin_le_one θ)
  simpa only [sineKernel,ENNReal.rpow_zero] using
    ENNReal.rpow_le_rpow_of_exponent_ge hbase (show -v ≤ 0 by linarith)
theorem angularEnergyConstant_lt_top {v : ℝ} (hv : 0 < v) (hv1 : v < 1) :
    angularEnergyConstant v < ∞ := sineKernel_lintegral_lt_top hv hv1 _ _
theorem sine_shift_ne_zero_ae (c : ℝ) :
    ∀ᵐ θ : ℝ ∂volume, Real.sin (θ-c) ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  apply measure_mono_null (t := range (fun n : ℤ => (n : ℝ)*Real.pi+c))
  · intro θ hθ
    obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp hθ
    exact ⟨n,by linarith⟩
  · exact (countable_range _).measure_zero volume
theorem sineKernel_shift_integral {v : ℝ} (hv : 0 < v) (hv1 : v < 1) (c : ℝ) :
    (∫⁻ θ : ℝ in Ioc 0 (2*Real.pi), sineKernel v (θ-c)) = angularEnergyConstant v := by
  let f : ℝ → ℝ := fun θ => |Real.sin θ|^(-v)
  have hp : Function.Periodic f (2*Real.pi) := by intro θ; simp [f]
  have hi : IntervalIntegrable (fun θ => f (θ-c)) volume 0 (2*Real.pi) := by
    simpa only [f, neg_add_cancel, sub_add_cancel] using
      (intervalIntegrable_sine_power hv hv1 (-c) (2*Real.pi-c)).comp_sub_right c
  have hnon : ∀ θ, 0 ≤ f θ := fun θ => Real.rpow_nonneg (abs_nonneg _) _
  have he : (∫⁻ θ : ℝ in Ioc 0 (2*Real.pi), sineKernel v (θ-c)) =
      ENNReal.ofReal (∫ θ : ℝ in Ioc 0 (2*Real.pi), f (θ-c)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi.1 (Filter.Eventually.of_forall (fun θ => hnon (θ-c)))]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (sine_shift_ne_zero_ae c)] with θ hθ
    exact ENNReal.ofReal_rpow_of_pos (abs_pos.mpr hθ)
  rw [he,angularEnergyConstant,sineKernel_lintegral_eq hv hv1]
  congr 1
  rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2*Real.pi),
    intervalIntegral.integral_comp_sub_right]
  rw [zero_sub]
  change (∫ x in -c..2*Real.pi-c, f x) = ∫ x in Ioc 0 (2*Real.pi), f x
  rw [show 2*Real.pi-c = -c+2*Real.pi by ring,
    hp.intervalIntegral_add_eq (-c) 0,zero_add,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2*Real.pi)]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
theorem sourceProjection_sub (θ : ℝ) (x y : Plane) :
    sourceProjection θ (x-y) = sourceProjection θ x - sourceProjection θ y := by
  simp only [sourceProjection,PiLp.sub_apply]
  ring
theorem abs_sourceProjection (θ : ℝ) {z : Plane} (hz : z ≠ 0) :
    |sourceProjection θ z| = ‖z‖ * |Real.sin (θ-planePhase z)| := by
  let w := Complex.orthonormalBasisOneI.repr.symm z
  have hw : w ≠ 0 := by
    intro h
    have hn := congrArg norm h
    simp only [w,LinearIsometryEquiv.norm_map,norm_zero] at hn
    exact hz (norm_eq_zero.mp hn)
  have hn : ‖w‖ = ‖z‖ := LinearIsometryEquiv.norm_map _ _
  have hre : w.re = z 0 := by simp [w,Complex.orthonormalBasisOneI_repr_symm_apply]
  have him : w.im = z 1 := by simp [w,Complex.orthonormalBasisOneI_repr_symm_apply]
  have he : sourceProjection θ z = -‖z‖ * Real.sin (θ-planePhase z) := by
    rw [Real.sin_sub]
    change -Real.sin θ*z 0+Real.cos θ*z 1 =
      -‖z‖*(Real.sin θ*Real.cos (Complex.arg w)-Real.cos θ*Real.sin (Complex.arg w))
    rw [Complex.cos_arg hw,Complex.sin_arg,hre,him,hn]
    field_simp [norm_ne_zero_iff.mpr hz]
    ring
  rw [he,abs_mul,abs_neg,abs_norm]
theorem sourceProjection_kernel_factor {t : ℝ} (ht : 0 < t) (θ : ℝ) (z : Plane) :
    (ENNReal.ofReal |sourceProjection θ z|)^(-t) =
      (ENNReal.ofReal ‖z‖)^(-t) * sineKernel t (θ-planePhase z) := by
  by_cases hz : z = 0
  · subst z
    simp only [sourceProjection,PiLp.zero_apply,mul_zero,add_zero,abs_zero,norm_zero,
      ENNReal.ofReal_zero,ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr ht)]
    exact (ENNReal.top_mul (ne_of_gt (zero_lt_one.trans_le
      (one_le_sineKernel ht.le _)))).symm
  · rw [abs_sourceProjection θ hz,ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    rfl
theorem projected_energy_formula (μ : Measure Plane) [IsFiniteMeasure μ] (t θ : ℝ) :
    rieszEnergyOn (projectedMeasure μ θ) t =
      ∫⁻ z : Plane × Plane, (ENNReal.ofReal |sourceProjection θ (z.1-z.2)|)^(-t) ∂μ.prod μ := by
  have hm : Measurable (sourceProjection θ) := by unfold sourceProjection; fun_prop
  rw [rieszEnergyOn,projectedMeasure,Measure.map_prod_map μ μ hm hm,
    lintegral_map (by fun_prop) (hm.prodMap hm)]
  apply lintegral_congr
  intro z
  simp only [Prod.map,edist_dist,Real.dist_eq,sourceProjection_sub]
theorem differenceEnergyMeasure_mass (μ : Measure Plane) (t : ℝ) :
    differenceEnergyMeasure μ t univ = rieszEnergyOn μ t := by
  rw [differenceEnergyMeasure,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  rfl
theorem projected_energy_weighted_formula (μ : Measure Plane) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    rieszEnergyOn (projectedMeasure μ θ) t =
      ∫⁻ z : Plane × Plane, sineKernel t (θ-planePhase (z.1-z.2))
        ∂differenceEnergyMeasure μ t := by
  rw [projected_energy_formula,differenceEnergyMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (by unfold sineKernel planePhase; fun_prop)]
  apply lintegral_congr
  intro z
  simp only [Pi.mul_apply]
  rw [sourceProjection_kernel_factor ht,edist_dist,dist_eq_norm]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ENNReal RealInnerProductSpace
theorem inner_sourceNormal (θ : ℝ) (x : Plane) :
    ⟪x, sourceNormal θ⟫ = sourceProjection θ x := by
  simp [sourceNormal, sourceProjection, PiLp.inner_apply, Fin.sum_univ_two]
theorem source_fourier_slice (μ : Measure Plane) [IsFiniteMeasure μ] (θ ξ : ℝ) :
    sourceFourier (projectedMeasure μ θ) ξ = sourceFourier μ (ξ • sourceNormal θ) := by
  simp only [sourceFourier, charFun_apply, projectedMeasure]
  rw [integral_map (by unfold sourceProjection; fun_prop) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with x
  congr 2
  simp only [inner_smul_right, inner_sourceNormal, Real.inner_apply, smul_eq_mul]
  congr 1
  ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace
theorem periodic_lintegral_interval {T : ℝ} (hT : 0 < T)
    (f : ℝ → ℝ≥0∞) (hf : Function.Periodic f T) (a : ℝ) :
    (∫⁻ θ in Ioc a (a+T), f θ) = ∫⁻ θ in Ioc 0 T, f θ := by
  let : Fact (0 < T) := ⟨hT⟩
  have h₁ := AddCircle.lintegral_preimage T a hf.lift
  have h₂ := AddCircle.lintegral_preimage T 0 hf.lift
  simpa using h₁.trans h₂.symm
theorem periodic_lintegral_shift {T : ℝ} (hT : 0 < T)
    (f : ℝ → ℝ≥0∞) (hf : Function.Periodic f T) (c : ℝ) :
    (∫⁻ θ in Ioc 0 T, f (θ+c)) = ∫⁻ θ in Ioc 0 T, f θ := by
  let : Fact (0 < T) := ⟨hT⟩
  have h₁ := AddCircle.lintegral_preimage T 0
    (fun θ : AddCircle T => hf.lift (θ+(c : AddCircle T)))
  have h₂ := AddCircle.lintegral_preimage T 0 hf.lift
  have h₃ := lintegral_add_right_eq_self (μ := (volume : Measure (AddCircle T))) hf.lift (c : AddCircle T)
  simpa only [zero_add, ← QuotientAddGroup.mk_add, Function.Periodic.lift_coe] using h₁.trans (h₃.trans h₂.symm)
theorem normal_eq_direction (θ : ℝ) :
    sourceNormal θ = sourceDirection (θ+Real.pi/2) := by
  ext i
  fin_cases i <;> simp [sourceNormal, sourceDirection,
    Complex.orthonormalBasisOneI_repr_apply, Real.cos_add, Real.sin_add, -Complex.ofReal_sin, -Complex.ofReal_cos]
theorem continuous_sourceDirection : Continuous sourceDirection := by
  unfold sourceDirection
  fun_prop
theorem sourceDirection_periodic : Function.Periodic sourceDirection (2*Real.pi) := by
  intro θ
  simp [sourceDirection]
theorem plane_polar_lintegral (f : Plane → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ θ in Ioc 0 (2*Real.pi), ∫⁻ r in Ioi (0:ℝ),
      ENNReal.ofReal r * f (r • sourceDirection θ)) = ∫⁻ z : Plane, f z := by
  have h := Complex.lintegral_comp_polarCoord_symm
    (fun z => f (Complex.orthonormalBasisOneI.repr z))
  have hμ := (LinearIsometryEquiv.measurePreserving
    Complex.orthonormalBasisOneI.repr).lintegral_comp_emb
      Complex.orthonormalBasisOneI.repr.toHomeomorph.measurableEmbedding f
  rw [hμ] at h
  change (∫⁻ p : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi,
    ENNReal.ofReal p.1 * f (Complex.orthonormalBasisOneI.repr
      (Complex.polarCoord.symm p))) = _ at h
  have he (r θ : ℝ) : Complex.orthonormalBasisOneI.repr
      (Complex.polarCoord.symm (r,θ)) = r • sourceDirection θ := by
    rw [Complex.polarCoord_symm_apply]
    change Complex.orthonormalBasisOneI.repr (r • (Real.cos θ + Real.sin θ * Complex.I)) = _
    exact Complex.orthonormalBasisOneI.repr.map_smul r _
  simp_rw [he] at h
  change (∫⁻ p : ℝ × ℝ, ENNReal.ofReal p.1 * f (p.1 • sourceDirection p.2)
    ∂(volume.prod volume).restrict (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi)) = _ at h
  have hsd_c : Continuous sourceDirection := by unfold sourceDirection; fun_prop
  have hm : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 * f (p.1 • sourceDirection p.2)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hf.comp (measurable_fst.smul (hsd_c.measurable.comp measurable_snd)))
  rw [← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable] at h
  rw [lintegral_lintegral_swap hm.aemeasurable] at h
  rw [restrict_Ioo_eq_restrict_Ioc] at h
  let F : ℝ → ℝ≥0∞ := fun θ => ∫⁻ r in Ioi (0:ℝ),
    ENNReal.ofReal r * f (r • sourceDirection θ)
  have hF : Function.Periodic F (2*Real.pi) := by
    intro θ
    simp only [F,sourceDirection_periodic θ]
  have ha := periodic_lintegral_interval (by positivity : 0 < 2*Real.pi) F hF (-Real.pi)
  have hend : -Real.pi+2*Real.pi = Real.pi := by ring
  rw [hend] at ha
  exact ha.symm.trans h
theorem plane_polar_weighted_lintegral (f : Plane → ℝ≥0∞) (hf : Measurable f) (s : ℝ) :
    (∫⁻ θ in Ioc 0 (2*Real.pi), ∫⁻ r in Ioi (0:ℝ),
      f (r • sourceDirection θ) * ENNReal.ofReal (r^(s-1))) =
        ∫⁻ z : Plane, f z * ENNReal.ofReal (‖z‖^(s-2)) := by
  rw [← plane_polar_lintegral _ (by fun_prop)]
  apply lintegral_congr
  intro θ
  apply lintegral_congr_ae
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
  rw [norm_smul, norm_sourceDirection, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have hpow : r * r^(s-2) = r^(s-1) := by
    nth_rw 1 [← Real.rpow_one r]
    rw [← Real.rpow_add hr]
    congr 1
    ring
  rw [mul_left_comm, ← ENNReal.ofReal_mul hr.le, hpow]
theorem normal_polar_weighted_lintegral (f : Plane → ℝ≥0∞) (hf : Measurable f) (s : ℝ) :
    (∫⁻ θ in Ioc 0 (2*Real.pi), ∫⁻ r in Ioi (0:ℝ),
      f (r • sourceNormal θ) * ENNReal.ofReal (r^(s-1))) =
        ∫⁻ z : Plane, f z * ENNReal.ofReal (‖z‖^(s-2)) := by
  simp_rw [normal_eq_direction]
  let F : ℝ → ℝ≥0∞ := fun θ => ∫⁻ r in Ioi (0:ℝ),
    f (r • sourceDirection θ) * ENNReal.ofReal (r^(s-1))
  have hF : Function.Periodic F (2*Real.pi) := by
    intro θ
    simp only [F,sourceDirection_periodic θ]
  exact (periodic_lintegral_shift (by positivity) F hF (Real.pi/2)).trans
    (plane_polar_weighted_lintegral f hf s)
theorem even_lintegral_real (f : ℝ → ℝ≥0∞) (he : ∀ x, f (-x) = f x) :
    (∫⁻ r : ℝ, f r) = 2 * ∫⁻ r in Ioi (0:ℝ), f r := by
  have h := lintegral_neg_eq_self (μ := (volume : Measure ℝ)) ((Ioi (0:ℝ)).indicator f)
  have hi (x : ℝ) : (Ioi (0:ℝ)).indicator f (-x) = (Iio (0:ℝ)).indicator f x := by
    by_cases hx : x < 0 <;> simp [Set.indicator, hx, he]
  simp_rw [hi] at h
  rw [lintegral_indicator measurableSet_Iio,lintegral_indicator measurableSet_Ioi] at h
  rw [← lintegral_add_compl f measurableSet_Ioi,compl_Ioi,
    ← restrict_Iio_eq_restrict_Iic,h,two_mul]
theorem even_polar_slice_average (f : Plane → ℝ≥0∞) (hf : Measurable f)
    (he : ∀ z, f (-z) = f z) (s : ℝ) :
    (∫⁻ θ in Ioc 0 (2*Real.pi), ∫⁻ r : ℝ,
      f (r • sourceNormal θ) * ENNReal.ofReal (|r|^(s-1))) =
        2 * ∫⁻ z : Plane, f z * ENNReal.ofReal (‖z‖^(s-2)) := by
  have h (θ : ℝ) : (∫⁻ r : ℝ,
      f (r • sourceNormal θ) * ENNReal.ofReal (|r|^(s-1))) =
      2 * ∫⁻ r in Ioi (0:ℝ), f (r • sourceNormal θ) * ENNReal.ofReal (r^(s-1)) := by
    rw [even_lintegral_real _ (by intro r; simp only [neg_smul, he,abs_neg])]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
    rw [abs_of_pos hr]
  simp_rw [h]
  rw [lintegral_const_mul' _ _ (by norm_num),normal_polar_weighted_lintegral f hf s]
theorem source_slice_average (μ : Measure Plane) [IsFiniteMeasure μ] (s : ℝ) :
    (∫⁻ θ in Ioc 0 (2*Real.pi), sourceSliceEnergy μ s θ) =
      2 * ∫⁻ z : Plane, ENNReal.ofReal (‖sourceFourier μ z‖^2) *
        ENNReal.ofReal (‖z‖^(s-2)) := by
  unfold sourceSliceEnergy
  refine even_polar_slice_average (fun z => ENNReal.ofReal (‖sourceFourier μ z‖^2))
    (by unfold sourceFourier; fun_prop) ?_ s
  intro z
  simp [sourceFourier,smul_neg,charFun_neg]
theorem source_slice_average_energy (μ : Measure Plane) [IsFiniteMeasure μ]
    {s : ℝ} (hs : 0 < s) (hs2 : s < 2) :
    ENNReal.ofReal (sourceEnergyConstant 2 s) *
      (∫⁻ θ in Ioc 0 (2*Real.pi), sourceSliceEnergy μ s θ) = 2 * rieszEnergy μ s := by
  rw [source_slice_average,planar_fourier_energy_identity μ hs hs2,mul_left_comm]
theorem measurable_sourceSliceEnergy (μ : Measure Plane) [IsFiniteMeasure μ]
    (s : ℝ) : Measurable (sourceSliceEnergy μ s) := by
  unfold sourceSliceEnergy
  have h : Measurable (fun p : ℝ × ℝ =>
    ENNReal.ofReal (‖sourceFourier μ (p.2 • sourceNormal p.1)‖^2) *
      ENNReal.ofReal (|p.2|^(s-1))) := by
    unfold sourceFourier sourceNormal
    fun_prop
  exact h.lintegral_prod_right
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
theorem continuous_sourceFrame (θ : ℝ) : Continuous (sourceFrame θ) := by
  have he : sourceFrame θ = fun p : ℝ × ℝ => p.1 • sourceNormal θ + p.2 • sourceDirection θ := by
    funext p
    exact sourceFrame_eq θ p.1 p.2
  rw [he]
  fun_prop
theorem sourceFrame_measurePreserving (θ : ℝ) :
    MeasurePreserving (sourceFrame θ) volume volume := by
  have h₁ : MeasurePreserving (fun p : ℝ × ℝ => p.swap) volume volume :=
    Measure.measurePreserving_swap
  have h₂ : MeasurePreserving (fun p : ℝ × ℝ => Complex.measurableEquivRealProd.symm p)
      volume volume := Complex.volume_preserving_equiv_real_prod.symm
  have h₃ : MeasurePreserving (fun z : ℂ => rotation (Circle.exp θ) z) volume volume :=
    LinearIsometryEquiv.measurePreserving (rotation (Circle.exp θ))
  have h₄ : MeasurePreserving (fun z : ℂ => Complex.orthonormalBasisOneI.repr z) volume volume :=
    LinearIsometryEquiv.measurePreserving Complex.orthonormalBasisOneI.repr
  exact h₄.comp (h₃.comp (h₂.comp h₁))
theorem measurable_projectedDensity (a : Plane → ℝ≥0∞) (ha : Measurable a) (θ : ℝ) :
    Measurable (projectedDensity a θ) := by
  exact (ha.comp (continuous_sourceFrame θ).measurable).lintegral_prod_right'
theorem projectedMeasure_withDensity (a : Plane → ℝ≥0∞) (ha : Measurable a) (θ : ℝ) :
    projectedMeasure (volume.withDensity a) θ = volume.withDensity (projectedDensity a θ) := by
  have hP : Measurable (sourceProjection θ) := by unfold sourceProjection; fun_prop
  ext S hS
  rw [projectedMeasure,Measure.map_apply hP hS,withDensity_apply _ (hS.preimage hP),
    withDensity_apply _ hS]
  have h := (sourceFrame_measurePreserving θ).setLIntegral_comp_preimage (hS.preimage hP) ha
  have hset : sourceFrame θ ⁻¹' (sourceProjection θ ⁻¹' S) = S ×ˢ univ := by
    ext ⟨z,r⟩
    simp only [mem_preimage,sourceProjection_frame,mem_prod,mem_univ,and_true]
  rw [hset] at h
  change (∫⁻ p : ℝ × ℝ in S ×ˢ univ, a (sourceFrame θ p) ∂volume.prod volume) = _ at h
  have hsf_c : Continuous (sourceFrame θ) := by rw [show sourceFrame θ = fun p => p.1 • sourceNormal θ + p.2 • sourceDirection θ by funext p; exact sourceFrame_eq θ p.1 p.2]; fun_prop
  have hcomp_m : AEMeasurable (a ∘ sourceFrame θ) ((volume.prod volume).restrict (S ×ˢ univ)) := (ha.comp hsf_c.measurable).aemeasurable
  rw [show (∫⁻ p : ℝ × ℝ in S ×ˢ univ, a (sourceFrame θ p) ∂volume.prod volume) = ∫⁻ p : ℝ × ℝ in S ×ˢ univ, (a ∘ sourceFrame θ) p ∂volume.prod volume from rfl, setLIntegral_prod _ hcomp_m] at h
  simp only [Function.comp_apply] at h
  simpa only [setLIntegral_univ,projectedDensity] using h.symm
theorem sourceFrame_inverse (θ : ℝ) (x : Plane) :
    sourceFrame θ (sourceProjection θ x,sourceAlong θ x) = x := by
  rw [sourceFrame_eq]
  ext i
  fin_cases i <;>
    simp [sourceProjection,sourceAlong,sourceNormal,sourceDirection,
      Complex.orthonormalBasisOneI_repr_apply,-Complex.ofReal_cos,-Complex.ofReal_sin] <;>
    nlinarith [congrArg (fun a : ℝ => x 0*a) (Real.sin_sq_add_cos_sq θ),
      congrArg (fun a : ℝ => x 1*a) (Real.sin_sq_add_cos_sq θ)]
theorem sourceFrame_line (θ : ℝ) (x : Plane) (r : ℝ) :
    sourceFrame θ (sourceProjection θ x,r+sourceAlong θ x) = x + r • sourceDirection θ := by
  have hx := sourceFrame_inverse θ x
  rw [sourceFrame_eq] at hx
  rw [sourceFrame_eq,add_smul]
  calc
    _ = (sourceProjection θ x • sourceNormal θ + sourceAlong θ x • sourceDirection θ) +
        r • sourceDirection θ := by abel
    _ = _ := by rw [hx]
theorem projectedDensity_line (a : Plane → ℝ≥0∞) (θ : ℝ) (x : Plane) :
    projectedDensity a θ (sourceProjection θ x) = ∫⁻ r : ℝ, a (x+r • sourceDirection θ) := by
  have h := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun r => a (sourceFrame θ (sourceProjection θ x,r))) (sourceAlong θ x)
  simp_rw [sourceFrame_line] at h
  exact h.symm
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal FourierTransform SchwartzMap
theorem weighted_power_cancel {x : ℝ} (hx : 0 < x) (A B a : ℝ) :
    (A*x^a)*(B*x^(-a)) = A*B := by
  calc
    _ = (A*B)*(x^a*x^(-a)) := by ring
    _ = _ := by rw [← Real.rpow_add hx,add_neg_cancel,Real.rpow_zero,mul_one]
theorem weighted_power_square {x : ℝ} (hx : 0 ≤ x) (A a : ℝ) :
    (A*x^(a/2))^2 = A^2*x^a := by
  rw [mul_pow, ← Real.rpow_mul_natCast hx]
  congr 2
  ring
theorem line_weighted_cauchy (F G : ℝ → ℝ) (hF : Measurable F) (hG : Measurable G)
    (hFn : ∀ x, 0 ≤ F x) (hGn : ∀ x, 0 ≤ G x) (u : ℝ) :
    (∫⁻ x : ℝ, ENNReal.ofReal (F x*G x)) ≤
      (∫⁻ x : ℝ, ENNReal.ofReal ((F x)^2*|x|^(1-u)))^(1/2 : ℝ) *
      (∫⁻ x : ℝ, ENNReal.ofReal ((G x)^2*|x|^(u-1)))^(1/2 : ℝ) := by
  let A : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (F x * |x|^((1-u)/2))
  let B : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (G x * |x|^((u-1)/2))
  have hA : Measurable A := by dsimp [A]; fun_prop
  have hB : Measurable B := by dsimp [B]; fun_prop
  have hprod : (∫⁻ x : ℝ, ENNReal.ofReal (F x*G x)) = ∫⁻ x : ℝ, (A*B) x := by
    apply lintegral_congr_ae
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx
    dsimp [A,B]
    rw [← ENNReal.ofReal_mul (mul_nonneg (hFn x) (Real.rpow_nonneg (abs_nonneg x) _)),
      show (u-1)/2 = -((1-u)/2) by ring,
      weighted_power_cancel (abs_pos.mpr hx)]
  have hsqA : (∫⁻ x : ℝ, A x^(2 : ℝ)) =
      ∫⁻ x : ℝ, ENNReal.ofReal ((F x)^2*|x|^(1-u)) := by
    apply lintegral_congr
    intro x
    dsimp [A]
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow
      (mul_nonneg (hFn x) (Real.rpow_nonneg (abs_nonneg x) _)),
      weighted_power_square (abs_nonneg x)]
  have hsqB : (∫⁻ x : ℝ, B x^(2 : ℝ)) =
      ∫⁻ x : ℝ, ENNReal.ofReal ((G x)^2*|x|^(u-1)) := by
    apply lintegral_congr
    intro x
    dsimp [B]
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow
      (mul_nonneg (hGn x) (Real.rpow_nonneg (abs_nonneg x) _)),
      weighted_power_square (abs_nonneg x)]
  rw [hprod, ← hsqA, ← hsqB]
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume
    (show (2 : ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
    hA.aemeasurable hB.aemeasurable
theorem schwartz_measure_pairing (μ : Measure ℝ) [IsFiniteMeasure μ] (f : 𝓢(ℝ, ℂ)) :
    (∫ x, f x ∂μ) = ∫ ξ : ℝ, (𝓕⁻ f) ξ * sourceFourier μ ξ := by
  have h := sourceFourier_integral_swap μ ((𝓕⁻ f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (𝓕⁻ f).integrable
  simpa only [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq] using h.symm
theorem schwartz_inverse_weight (f : 𝓢(ℝ, ℂ)) (v : ℝ) :
    (∫⁻ ξ : ℝ, ENNReal.ofReal (‖(𝓕⁻ f) ξ‖^2 * |ξ|^v)) =
      ∫⁻ ξ : ℝ, ENNReal.ofReal (‖(𝓕 f) ξ‖^2 * |ξ|^v) := by
  have he (ξ : ℝ) : (𝓕⁻ f) ξ = (𝓕 f) (-ξ) := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
    rfl
  simp_rw [he]
  simpa only [abs_neg] using lintegral_neg_eq_self (μ := volume)
    (fun ξ : ℝ => ENNReal.ofReal (‖(𝓕 f) ξ‖^2 * |ξ|^v))
theorem source_fourier_pairing (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : 𝓢(ℝ, ℂ)) {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    (ENNReal.ofReal (sourceEnergyConstant 1 u))^(1/2 : ℝ) *
        ENNReal.ofReal (‖∫ x, f x ∂μ‖) ≤
      (rieszEnergyOn μ u)^(1/2 : ℝ) *
        (∫⁻ ξ : ℝ, ENNReal.ofReal (‖(𝓕 f) ξ‖^2 * |ξ|^(1-u)))^(1/2 : ℝ) := by
  have hnorm : ENNReal.ofReal (‖∫ x, f x ∂μ‖) ≤
      ∫⁻ ξ : ℝ, ENNReal.ofReal (‖(𝓕⁻ f) ξ‖ * ‖sourceFourier μ ξ‖) := by
    rw [schwartz_measure_pairing]
    simpa only [← ofReal_norm, norm_mul] using enorm_integral_le_lintegral_enorm
      (fun ξ : ℝ => (𝓕⁻ f) ξ * sourceFourier μ ξ)
  have hcs := line_weighted_cauchy (fun ξ => ‖(𝓕⁻ f) ξ‖)
    (fun ξ => ‖sourceFourier μ ξ‖) (by fun_prop)
    (by unfold sourceFourier; fun_prop) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) u
  rw [schwartz_inverse_weight] at hcs
  have h := mul_le_mul_right (hnorm.trans hcs)
    ((ENNReal.ofReal (sourceEnergyConstant 1 u))^(1/2 : ℝ))
  rw [line_fourier_energy_identity μ hu hu1,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1/2)]
  have he : (∫⁻ ξ : ℝ, ENNReal.ofReal (‖sourceFourier μ ξ‖^2 * |ξ|^(u-1))) =
      ∫⁻ ξ : ℝ, ENNReal.ofReal (‖sourceFourier μ ξ‖^2) * ENNReal.ofReal (|ξ|^(u-1)) := by
    apply lintegral_congr
    intro ξ
    exact ENNReal.ofReal_mul (sq_nonneg _)
  rw [he] at h
  convert h using 1
  · rfl
  · ac_rfl
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
theorem density_energy_holder (μ : Measure V) [SFinite μ]
    (h : V → ℝ≥0∞) (hh : Measurable h) {p q u : ℝ} (hpq : p.HolderConjugate q)
    (hnorm : (∫⁻ x, (h x)^q ∂μ) = 1) :
    rieszEnergyOn (μ.withDensity h) u ≤ (rieszEnergyOn μ (u*p))^(1/p) := by
  let K : V × V → ℝ≥0∞ := fun z => (edist z.1 z.2)^(-u)
  let H : V × V → ℝ≥0∞ := fun z => h z.1*h z.2
  have hK : Measurable K := by dsimp [K]; fun_prop
  have hH : Measurable H := by dsimp [H]; fun_prop
  have he : rieszEnergyOn (μ.withDensity h) u = ∫⁻ z : V × V, (K*H) z ∂μ.prod μ := by
    rw [rieszEnergyOn, prod_withDensity hh hh,
      lintegral_withDensity_eq_lintegral_mul _ hH hK]
    apply lintegral_congr
    intro z
    exact mul_comm _ _
  have hp : (∫⁻ z : V × V, (K z)^p ∂μ.prod μ) = rieszEnergyOn μ (u*p) := by
    apply lintegral_congr
    intro z
    dsimp [K]
    rw [← ENNReal.rpow_mul]
    congr 1
    ring
  have hq : (∫⁻ z : V × V, (H z)^q ∂μ.prod μ) = 1 := by
    simp_rw [H, ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.nonneg]
    rw [lintegral_prod_mul (f := fun x => h x^q) (g := fun x => h x^q)
      (by fun_prop) (by fun_prop),hnorm,mul_one]
  have hb := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.prod μ) hpq
    hK.aemeasurable hH.aemeasurable
  simpa only [← he,hp,hq,ENNReal.one_rpow,mul_one] using hb
omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem finiteMeasure_normalized_density (μ : Measure V) [IsFiniteMeasure μ]
    (h : V → ℝ≥0∞) (hh : Measurable h) {p q : ℝ} (hpq : p.HolderConjugate q)
    (hnorm : (∫⁻ x, (h x)^q ∂μ) = 1) : IsFiniteMeasure (μ.withDensity h) := by
  have hb := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (f := fun _ => 1) (g := h) measurable_const.aemeasurable hh.aemeasurable
  simp only [Pi.mul_apply,one_mul,ENNReal.one_rpow,lintegral_const,hnorm,mul_one] at hb
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact hb.trans_lt (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hpq.nonneg) (measure_ne_top _ _))
theorem bounded_riesz_kernel {d D u t : ℝ} (hd : 0 ≤ d) (hD : 0 < D)
    (hdD : d ≤ D) (hu : 0 < u) (hut : u < t) :
    (ENNReal.ofReal d)^(-u) ≤ ENNReal.ofReal (D^(t-u)) * (ENNReal.ofReal d)^(-t) := by
  rcases eq_or_lt_of_le hd with hz | hp
  · subst d
    rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
      ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hD _)).ne']
  · rw [ENNReal.ofReal_rpow_of_pos hp, ENNReal.ofReal_rpow_of_pos hp,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hD.le _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      d^(-u) = d^(t-u)*d^(-t) := by rw [← Real.rpow_add hp]; congr 1; ring
      _ ≤ D^(t-u)*d^(-t) := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hp.le hdD (sub_pos.mpr hut).le) (Real.rpow_nonneg hp.le _)
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem bounded_riesz_energy (μ : Measure V) [SFinite μ] {D u t : ℝ}
    (hD : 0 < D) (hu : 0 < u) (hut : u < t)
    (hdiam : ∀ᵐ z : V × V ∂μ.prod μ, dist z.1 z.2 ≤ D) :
    rieszEnergyOn μ u ≤ ENNReal.ofReal (D^(t-u)) * rieszEnergyOn μ t := by
  rw [rieszEnergyOn,rieszEnergyOn,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hdiam] with z hz
  rw [edist_dist]
  exact bounded_riesz_kernel dist_nonneg hD hz hu hut
theorem density_energy_of_diameter (μ : Measure V) [SFinite μ]
    (h : V → ℝ≥0∞) (hh : Measurable h) {D p q u t : ℝ}
    (hpq : p.HolderConjugate q) (hu : 0 < u) (hD : 0 < D) (hupt : u*p < t)
    (hnorm : (∫⁻ x, (h x)^q ∂μ) = 1)
    (hdiam : ∀ᵐ z : V × V ∂μ.prod μ, dist z.1 z.2 ≤ D) :
    rieszEnergyOn (μ.withDensity h) u ≤
      (ENNReal.ofReal (D^(t-u*p)) * rieszEnergyOn μ t)^(1/p) := by
  exact (density_energy_holder μ h hh hpq hnorm).trans
    (ENNReal.rpow_le_rpow (bounded_riesz_energy μ hD (mul_pos hu hpq.pos) hupt hdiam)
      (one_div_nonneg.mpr hpq.nonneg))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal FourierTransform SchwartzMap
theorem exists_normalized_dual_density {X : Type} [MeasurableSpace X]
    (μ : Measure X) (F : X → ℝ≥0∞) (hF : Measurable F) {p q : ℝ}
    (hpq : p.HolderConjugate q)
    (hN0 : (∫⁻ x, F x^p ∂μ) ≠ 0) (hNtop : (∫⁻ x, F x^p ∂μ) ≠ ∞) :
    ∃ h : X → ℝ≥0∞, Measurable h ∧ (∫⁻ x, h x^q ∂μ) = 1 ∧
      (∫⁻ x, F x*h x ∂μ) = (∫⁻ x, F x^p ∂μ)^(1/p) := by
  let N := ∫⁻ x, F x^p ∂μ
  let h : X → ℝ≥0∞ := fun x => F x^(p-1) * N^(-1/q)
  have hp1 : 0 < p-1 := sub_pos.mpr (Real.holderConjugate_iff.mp hpq).1
  have hc : N^(-1/q) ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero hN0 hNtop
  refine ⟨h, by dsimp [h]; fun_prop, ?_, ?_⟩
  · have he (x : X) : h x^q = F x^p * N⁻¹ := by
      dsimp [h]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.nonneg,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,hpq.sub_one_mul_conj]
      rw [show (-1/q)*q = -1 by field_simp [hpq.symm.pos.ne'], ENNReal.rpow_neg_one]
    simp_rw [he]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hN0),
      ENNReal.mul_inv_cancel hN0 hNtop]
  · have he (x : X) : F x*h x = F x^p * N^(-1/q) := by
      dsimp [h]
      have hr := ENNReal.rpow_add_of_nonneg (x := F x) 1 (p-1) zero_le_one hp1.le
      rw [show (1 : ℝ)+(p-1)=p by ring, ENNReal.rpow_one] at hr
      rw [← mul_assoc, ← hr]
    simp_rw [he]
    rw [lintegral_mul_const' _ _ hc]
    change N * N^(-1/q) = N^(1/p)
    conv_lhs => lhs; rw [← ENNReal.rpow_one N]
    rw [← ENNReal.rpow_add _ _ hN0 hNtop]
    congr 1
    have ht := hpq.one_div_add_one_div
    norm_num at ht
    simp only [neg_div,one_div]
    linarith
theorem fiber_dual_test_bound (η : Measure ℝ) [IsFiniteMeasure η]
    (f : 𝓢(ℝ, ℂ)) (h : ℝ → ℝ≥0∞) (hh : Measurable h) {D p q u t : ℝ}
    (hpq : p.HolderConjugate q) (hu : 0 < u) (hu1 : u < 1)
    (hD : 0 < D) (hupt : u*p < t) (hnorm : (∫⁻ x, h x^q ∂η) = 1)
    (hdiam : ∀ᵐ z : ℝ × ℝ ∂η.prod η, dist z.1 z.2 ≤ D) :
    (ENNReal.ofReal (sourceEnergyConstant 1 u))^(1/2 : ℝ) *
      ENNReal.ofReal (‖∫ x, f x ∂η.withDensity h‖) ≤
      (ENNReal.ofReal (D^(t-u*p)) * rieszEnergyOn η t)^(1/(2*p)) *
        (∫⁻ ξ : ℝ, ENNReal.ofReal (‖(𝓕 f) ξ‖^2 * |ξ|^(1-u)))^(1/2 : ℝ) := by
  let := finiteMeasure_normalized_density η h hh hpq hnorm
  have hpair := source_fourier_pairing (η.withDensity h) f hu hu1
  have he := density_energy_of_diameter η h hh hpq hu hD hupt hnorm hdiam
  apply hpair.trans
  apply mul_le_mul_left
  have hr := ENNReal.rpow_le_rpow he (by norm_num : (0 : ℝ) ≤ 1/2)
  rw [← ENNReal.rpow_mul] at hr
  convert hr using 1
  congr 1
  ring
theorem source_fiber_lp_bound (η : Measure ℝ) [IsFiniteMeasure η]
    (f : 𝓢(ℝ, ℝ)) (hf : ∀ x, 0 ≤ f x) {D p q u t : ℝ}
    (hpq : p.HolderConjugate q) (hu : 0 < u) (hu1 : u < 1)
    (hD : 0 < D) (hupt : u*p < t)
    (hdiam : ∀ᵐ z : ℝ × ℝ ∂η.prod η, dist z.1 z.2 ≤ D) :
    (ENNReal.ofReal (sourceEnergyConstant 1 u))^(1/2 : ℝ) *
      eLpNorm (fun x => f x) (ENNReal.ofReal p) η ≤
      (ENNReal.ofReal (D^(t-u*p)) * rieszEnergyOn η t)^(1/(2*p)) *
        (∫⁻ ξ : ℝ, ENNReal.ofReal
          (‖(𝓕 (complexSchwartz f)) ξ‖^2 * |ξ|^(1-u)))^(1/2 : ℝ) := by
  let F : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (f x)
  let N : ℝ≥0∞ := ∫⁻ x, F x^p ∂η
  have hnorm : eLpNorm (fun x => f x) (ENNReal.ofReal p) η = N^(1/p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
      (ENNReal.ofReal_pos.mpr hpq.pos).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hpq.nonneg]
    congr 1
    apply lintegral_congr
    intro x
    rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (hf x)]
  have hfinite := ((f.memLp_top η).mono_exponent
    (show ENNReal.ofReal p ≤ ∞ from le_top)).eLpNorm_lt_top
  change eLpNorm (fun x => f x) (ENNReal.ofReal p) η < ∞ at hfinite
  rw [hnorm] at hfinite
  have hNtop : N ≠ ∞ := by
    intro ht
    rw [ht, ENNReal.top_rpow_of_pos (one_div_pos.mpr hpq.pos)] at hfinite
    exact lt_irrefl _ hfinite
  rw [hnorm]
  by_cases hN0 : N = 0
  · rw [hN0,ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpq.pos),mul_zero]
    exact bot_le
  obtain ⟨h,hh,hq,hdual⟩ := exists_normalized_dual_density η F
    (by dsimp [F]; fun_prop) hpq hN0 hNtop
  let := finiteMeasure_normalized_density η h hh hpq hq
  have hi : Integrable (fun x => f x) (η.withDensity h) :=
    ((f.memLp_top (η.withDensity h)).mono_exponent (show (1 : ℝ≥0∞) ≤ ∞ from le_top)).integrable le_rfl
  have hnormIntegral : ENNReal.ofReal (‖∫ x, (complexSchwartz f) x ∂η.withDensity h‖) = N^(1/p) := by
    change ENNReal.ofReal (‖∫ x, (f x : ℂ) ∂η.withDensity h‖) = _
    rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg hf),
      ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hf),
      lintegral_withDensity_eq_lintegral_mul _ hh (by fun_prop)]
    rw [← hdual]
    apply lintegral_congr
    intro x
    exact mul_comm _ _
  have hb := fiber_dual_test_bound η (complexSchwartz f) h hh hpq hu hu1 hD hupt hq hdiam
  rwa [hnormIntegral] at hb
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal SchwartzMap FourierTransform Convolution
theorem sourceFiber_line_compact (a : Plane → ℝ) (hc : HasCompactSupport a) (θ z : ℝ) :
    HasCompactSupport (fun r : ℝ => a (sourceFrame θ (z,r))) := by
  apply HasCompactSupport.intro (hc.image (continuous_sourceAlong θ))
  intro r hr
  by_contra hn
  apply hr
  exact ⟨sourceFrame θ (z,r), subset_tsupport a hn, sourceAlong_frame θ z r⟩
theorem sourceSchwartzFiber_nonneg (a : Plane → ℝ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hn : ∀ x, 0 ≤ a x) (θ z : ℝ) :
    0 ≤ sourceSchwartzFiber a hc ha θ z := integral_nonneg (fun _ => hn _)
theorem sourceSchwartzFiber_density (a : Plane → ℝ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hn : ∀ x, 0 ≤ a x) (θ z : ℝ) :
    ENNReal.ofReal (sourceSchwartzFiber a hc ha θ z) =
      projectedDensity (fun x => ENNReal.ofReal (a x)) θ z := by
  apply ofReal_integral_eq_lintegral_ofReal
  · exact (ha.continuous.comp ((continuous_sourceFrame θ).comp (by fun_prop))).integrable_of_hasCompactSupport
      (sourceFiber_line_compact a hc θ z)
  · exact Filter.Eventually.of_forall (fun r => hn _)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal SchwartzMap FourierTransform RealInnerProductSpace
theorem sourceDensityMeasure_finite (a : Plane → ℝ) (hc : HasCompactSupport a)
    (ha : Continuous a) (hn : ∀ x, 0 ≤ a x) : IsFiniteMeasure (sourceDensityMeasure a) := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal (ha.integrable_of_hasCompactSupport hc)
    (Filter.Eventually.of_forall hn)]
  exact ENNReal.ofReal_ne_top
theorem sourceSchwartzFiber_measure (a : Plane → ℝ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hn : ∀ x, 0 ≤ a x) (θ : ℝ) :
    projectedMeasure (sourceDensityMeasure a) θ =
      volume.withDensity (fun z => ENNReal.ofReal (sourceSchwartzFiber a hc ha θ z)) := by
  rw [sourceDensityMeasure,projectedMeasure_withDensity _ ha.continuous.measurable.ennreal_ofReal]
  congr 1
  funext z
  exact (sourceSchwartzFiber_density a hc ha hn θ z).symm
theorem schwartz_density_fourier (f : 𝓢(ℝ, ℝ)) (hf : ∀ z, 0 ≤ f z) (ξ : ℝ) :
    (𝓕 (complexSchwartz f)) ξ =
      sourceFourier (volume.withDensity (fun z => ENNReal.ofReal (f z))) ξ := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  simp only [sourceFourier,charFun_apply]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (hf z)]
  change Complex.exp _ * (f z : ℂ) = (f z : ℂ) * Complex.exp _
  rw [mul_comm]
  congr 2
  simp only [Real.inner_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
  ring
theorem sourceSchwartzFiber_fourier (a : Plane → ℝ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hn : ∀ x, 0 ≤ a x) (θ ξ : ℝ) :
    (𝓕 (complexSchwartz (sourceSchwartzFiber a hc ha θ))) ξ =
      sourceFourier (sourceDensityMeasure a) (ξ • sourceNormal θ) := by
  let := sourceDensityMeasure_finite a hc ha.continuous hn
  rw [schwartz_density_fourier _ (sourceSchwartzFiber_nonneg a hc ha hn θ),
    ← sourceSchwartzFiber_measure a hc ha hn θ,source_fourier_slice]
theorem sourceSchwartzFiber_sliceEnergy (a : Plane → ℝ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hn : ∀ x, 0 ≤ a x) (θ s : ℝ) :
    (∫⁻ ξ : ℝ, ENNReal.ofReal
      (‖(𝓕 (complexSchwartz (sourceSchwartzFiber a hc ha θ))) ξ‖^2 * |ξ|^(s-1))) =
        sourceSliceEnergy (sourceDensityMeasure a) s θ := by
  simp_rw [sourceSchwartzFiber_fourier a hc ha hn θ]
  apply lintegral_congr
  intro ξ
  exact ENNReal.ofReal_mul (sq_nonneg _)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
theorem sourceFourier_convolution (μ ν : Measure V) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (ξ : V) :
    sourceFourier (μ ∗ ν) ξ = sourceFourier μ ξ * sourceFourier ν ξ := by
  exact charFun_conv _
theorem sourceFourier_convolution_norm_le (μ ν : Measure V) [IsFiniteMeasure μ]
    [IsProbabilityMeasure ν] (ξ : V) :
    ‖sourceFourier (μ ∗ ν) ξ‖ ≤ ‖sourceFourier μ ξ‖ := by
  rw [sourceFourier_convolution,norm_mul]
  have norm_bound : ‖sourceFourier ν ξ‖ ≤ 1 :=
    norm_charFun_le_one (μ := ν) ((-(2 * Real.pi)) • ξ)
  exact (mul_le_mul_of_nonneg_left norm_bound (norm_nonneg _)).trans_eq (mul_one _)
theorem rieszEnergyOn_convolution_probability_le (μ ν : Measure V) [IsFiniteMeasure μ]
    [IsProbabilityMeasure ν] {u : ℝ} (hu : 0 < u) (hun : u < Module.finrank ℝ V) :
    rieszEnergyOn (μ ∗ ν) u ≤ rieszEnergyOn μ u := by
  rw [source_fourier_energy_identity (μ ∗ ν) hu hun,source_fourier_energy_identity μ hu hun]
  apply mul_le_mul_right
  apply lintegral_mono
  intro ξ
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  exact pow_le_pow_left₀ (norm_nonneg _) (sourceFourier_convolution_norm_le μ ν ξ) 2
theorem rieszEnergy_convolution_probability_le (μ ν : Measure Plane) [IsFiniteMeasure μ]
    [IsProbabilityMeasure ν] {u : ℝ} (hu : 0 < u) (hu2 : u < 2) :
    rieszEnergy (μ ∗ ν) u ≤ rieszEnergy μ u := by
  rw [← rieszEnergyOn_plane,← rieszEnergyOn_plane]
  exact rieszEnergyOn_convolution_probability_le μ ν hu (by simpa [Plane] using hu2)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology Convolution
theorem sourceMollifier_smooth (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (sourceMollifier ε hε) := (sourceBump ε hε).contDiff_normed
theorem sourceMollifier_compact (ε : ℝ) (hε : 0 < ε) :
    HasCompactSupport (sourceMollifier ε hε) := (sourceBump ε hε).hasCompactSupport_normed
theorem sourceMollifier_support (ε : ℝ) (hε : 0 < ε) :
    Function.support (sourceMollifier ε hε) = ball (0 : Plane) ε :=
  (sourceBump ε hε).support_normed_eq
theorem sourceMollifier_energy_le (α : Measure Plane) [IsFiniteMeasure α]
    (ε : ℝ) (hε : 0 < ε) {s : ℝ} (hs : 0 < s) (hs2 : s < 2) :
    rieszEnergy (α ∗ sourceDensityMeasure (sourceMollifier ε hε)) s ≤ rieszEnergy α s :=
  rieszEnergy_convolution_probability_le α _ hs hs2
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal NNReal
theorem exists_frostman_above_one (E : Set Plane) (hE : IsCompact E)
    (hd : 1 < dimH E) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ ζ : ProbabilityMeasure Plane,
      (ζ : Measure Plane) Eᶜ = 0 ∧ NullSingletonClass (ζ : Measure Plane) ∧
      ∃ C : ℝ, 0 < C ∧ BallBound ζ (1+δ) C ∧
        ∀ u : ℝ, 0 < u → u < 1+δ → rieszEnergy ζ u < ∞ := by
  obtain ⟨a,ha1,ha⟩ := exists_between (lt_min hd (by norm_num : (1 : ℝ≥0∞) < 2))
  have ha2 := ha.trans_le (min_le_right _ _)
  have hatop : a ≠ ∞ := ne_of_lt (ha2.trans_le (le_top))
  have har1 : 1 < a.toReal := by
    simpa using (ENNReal.toReal_lt_toReal (by simp) hatop).mpr ha1
  have har2 : a.toReal < 2 := by
    simpa using (ENNReal.toReal_lt_toReal hatop (by simp)).mpr ha2
  have has : 0 < a.toNNReal := ENNReal.toNNReal_pos (zero_lt_one.trans ha1).ne' hatop
  obtain ⟨ζ,hζ,C,hC,hb⟩ := frostman_probability E hE has
    (by rw [ENNReal.coe_toNNReal hatop]; exact ha.trans_le (min_le_left _ _))
  have hball : BallBound ζ (1+(a.toReal-1)) C := by
    simpa only [BallBound, add_sub_cancel, ENNReal.toReal] using hb
  refine ⟨a.toReal-1,by linarith,by linarith,ζ,hζ,
    noAtoms_of_ball_bound ζ (by linarith) hball,C,hC,hball,?_⟩
  intro u hu hus
  exact rieszEnergy_lt_top_of_ball_bound ζ hu hus hball
theorem normalized_restriction_ball_bound (μ : ProbabilityMeasure Plane)
    {s C : ℝ} (hb : BallBound μ s C) (hC : 0 < C)
    (A : Set Plane) (hA : MeasurableSet A) (hpos : 0 < (μ : Measure Plane) A) :
    ∃ ν : ProbabilityMeasure Plane, (ν : Measure Plane) Aᶜ = 0 ∧
      ∃ D : ℝ, 0 < D ∧ BallBound ν s D ∧
        (ν : Measure Plane) = (ENNReal.ofReal (((μ : Measure Plane) A).toReal))⁻¹ •
          (μ : Measure Plane).restrict A := by
  let m := ((μ : Measure Plane) A).toReal
  have hm : 0 < m := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hmass : (μ : Measure Plane).restrict A univ = ENNReal.ofReal m := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  let ν₀ := ENNReal.ofReal m⁻¹ • (μ : Measure Plane).restrict A
  have hprob : IsProbabilityMeasure ν₀ := by
    constructor
    dsimp [ν₀]
    rw [hmass,
      ← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hm.ne',ENNReal.ofReal_one]
  let ν : ProbabilityMeasure Plane := ⟨ν₀,hprob⟩
  refine ⟨ν,?_,m⁻¹*C,mul_pos (inv_pos.mpr hm) hC,?_,?_⟩
  · simp [ν,ν₀,Measure.smul_apply,Measure.restrict_apply hA.compl]
  · intro x r hr
    change ν₀ (ball x r) ≤ _
    dsimp [ν₀]
    rw [Measure.restrict_apply measurableSet_ball]
    calc
      _ ≤ ENNReal.ofReal m⁻¹ * ENNReal.ofReal (C*r^s) :=
        mul_le_mul_right ((measure_mono inter_subset_left).trans (hb x r hr)) _
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  · change ENNReal.ofReal m⁻¹ • _ = (ENNReal.ofReal m)⁻¹ • _
    rw [ENNReal.ofReal_inv_of_pos hm]
theorem support_subset_carrier (μ : Measure Plane) {E : Set Plane}
    (hE : IsClosed E) (hμ : μ Eᶜ = 0) : μ.support ⊆ E :=
  μ.support_subset_of_isClosed hE hμ
theorem exists_distinct_support_points (μ : ProbabilityMeasure Plane)
    [NullSingletonClass (μ : Measure Plane)] :
    ∃ x ∈ (μ : Measure Plane).support, ∃ y ∈ (μ : Measure Plane).support, x ≠ y := by
  obtain ⟨x,hx⟩ := (μ : Measure Plane).nonempty_support (by
    intro h; have := congrArg (fun ν : Measure Plane => ν univ) h; simp at this)
  have hcomp : (μ : Measure Plane) {x}ᶜ = 1 := by
    rw [measure_compl (measurableSet_singleton x) (measure_ne_top _ _)]
    simp
  obtain ⟨y,hy,hyS⟩ := (μ : Measure Plane).nonempty_inter_support_of_pos
    (by rw [hcomp]; exact zero_lt_one)
  exact ⟨x,hx,y,hyS,fun he => hy (by simp [he])⟩
theorem radial_parameters {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 < 1+δ/2 ∧ 1+δ/2 < 2 ∧ 1 < 1+δ/8 ∧ 1+δ/8 < 2 ∧
      0 < 1-δ/4 ∧
      (1+δ/8)*(2-(1+δ/2)) < 1-δ/4 ∧
      1-δ/4 < 2-(1+δ/8) ∧ 1+δ/2 < 1+δ ∧ 1-δ/4 < 1+δ := by
  constructor <;> (try constructor) <;> (try constructor) <;>
    (try constructor) <;> (try constructor) <;> (try constructor) <;>
    (try constructor) <;> (try constructor) <;> nlinarith
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
theorem continuous_sourceUnitDirection : Continuous sourceUnitDirection :=
  continuous_sourceDirection.subtype_mk _
theorem measurable_sourceRadialUnit (x : Plane) : Measurable (sourceRadialUnit x) := by
  apply Measurable.subtype_mk
  unfold sourceRadialVector
  exact Measurable.ite (measurableSet_singleton x) measurable_const (by fun_prop)
theorem sourceRadialUnit_ray (x : Plane) (θ : ℝ) {r : ℝ} (hr : 0 < r) :
    sourceRadialUnit x (x+r • sourceDirection θ) = sourceUnitDirection θ := by
  have hne : x+r • sourceDirection θ ≠ x := by
    intro h
    have hn := congrArg (fun y : Plane => ‖y-x‖) h
    simp only [add_sub_cancel_left,norm_smul,norm_sourceDirection,mul_one,sub_self,norm_zero,
      Real.norm_eq_abs,abs_of_pos hr] at hn
    exact hr.ne' hn
  apply Subtype.ext
  simp [sourceRadialUnit,sourceRadialVector,hne,sourceUnitDirection,norm_smul,
    norm_sourceDirection,Real.norm_eq_abs,abs_of_pos hr,smul_smul,hr.ne']
theorem measurable_sourceRadialDensity (a : Plane → ℝ≥0∞)
    (ha : Measurable a) (x : Plane) : Measurable (sourceRadialDensity a x) := by
  unfold sourceRadialDensity
  have hsd_c : Continuous sourceDirection := by unfold sourceDirection; fun_prop
  have h : Measurable (fun p : ℝ × ℝ =>
    ENNReal.ofReal p.2 * a (x+p.2 • sourceDirection p.1)) :=
    (ENNReal.measurable_ofReal.comp measurable_snd).mul (ha.comp (measurable_const.add (measurable_snd.smul (hsd_c.measurable.comp measurable_fst))))
  exact h.lintegral_prod_right'
theorem translated_plane_polar_lintegral (f : Plane → ℝ≥0∞) (hf : Measurable f) (x : Plane) :
    (∫⁻ θ in Ioc 0 (2*Real.pi), ∫⁻ r in Ioi (0:ℝ),
      ENNReal.ofReal r * f (x+r • sourceDirection θ)) = ∫⁻ y : Plane, f y := by
  exact (plane_polar_lintegral (fun y => f (x+y)) (by fun_prop)).trans
    (lintegral_add_left_eq_self (μ := (volume : Measure Plane)) f x)
theorem sourceRadialUnit_withDensity (a : Plane → ℝ≥0∞) (ha : Measurable a) (x : Plane) :
    (volume.withDensity a).map (sourceRadialUnit x) =
      ((volume.restrict (Ioc 0 (2*Real.pi))).withDensity (sourceRadialDensity a x)).map
        sourceUnitDirection := by
  ext S hS
  rw [Measure.map_apply (measurable_sourceRadialUnit x) hS,
    Measure.map_apply continuous_sourceUnitDirection.measurable hS,
    withDensity_apply _ (hS.preimage (measurable_sourceRadialUnit x)),
    withDensity_apply _ (hS.preimage continuous_sourceUnitDirection.measurable)]
  let F : Plane → ℝ≥0∞ := (sourceRadialUnit x ⁻¹' S).indicator a
  have hF : Measurable F := ha.indicator (hS.preimage (measurable_sourceRadialUnit x))
  rw [← lintegral_indicator (hS.preimage (measurable_sourceRadialUnit x))]
  rw [← translated_plane_polar_lintegral F hF x]
  rw [← lintegral_indicator (hS.preimage continuous_sourceUnitDirection.measurable)]
  apply lintegral_congr
  intro θ
  by_cases hθ : sourceUnitDirection θ ∈ S
  · simp only [Set.indicator_of_mem (show θ ∈ sourceUnitDirection ⁻¹' S from hθ)]
    apply lintegral_congr_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
    have hy : x+r • sourceDirection θ ∈ sourceRadialUnit x ⁻¹' S := by
      simpa only [mem_preimage,sourceRadialUnit_ray x θ hr] using hθ
    change _ * (sourceRadialUnit x ⁻¹' S).indicator a _ = _
    rw [Set.indicator_of_mem hy]
  · simp only [Set.indicator_of_notMem (show θ ∉ sourceUnitDirection ⁻¹' S from hθ)]
    calc
      _ = ∫⁻ r in Ioi (0:ℝ), (0 : ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
        have hy : x+r • sourceDirection θ ∉ sourceRadialUnit x ⁻¹' S := by
          simpa only [mem_preimage,sourceRadialUnit_ray x θ hr] using hθ
        change _ * (sourceRadialUnit x ⁻¹' S).indicator a _ = 0
        rw [Set.indicator_of_notMem hy,mul_zero]
      _ = 0 := by simp
theorem sourceRadialDensity_le (a : Plane → ℝ≥0∞) (x : Plane) {D : ℝ}
    (hbound : ∀ y, a y ≠ 0 → dist y x ≤ D) (θ : ℝ) :
    sourceRadialDensity a x θ ≤ ENNReal.ofReal D * projectedDensity a θ (sourceProjection θ x) := by
  rw [projectedDensity_line]
  calc
    _ ≤ ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal D * a (x+r • sourceDirection θ) := by
      apply lintegral_mono_ae
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
      change 0 < r at hr
      by_cases hz : a (x+r • sourceDirection θ) = 0
      · simp [hz]
      · apply mul_le_mul_left
        apply ENNReal.ofReal_le_ofReal
        have h := hbound (x+r • sourceDirection θ) hz
        simpa [dist_eq_norm,norm_smul,norm_sourceDirection,Real.norm_eq_abs,abs_of_pos hr] using h
    _ = ENNReal.ofReal D * ∫⁻ r in Ioi (0:ℝ), a (x+r • sourceDirection θ) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right (lintegral_mono' Measure.restrict_le_self (le_refl _)) _
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology Convolution
theorem sourceMollifier_test_tendsto_at {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hlim : Tendsto ε atTop (𝓝 0)) (f : Plane → ℝ)
    (hf : Measurable f) (hc : ContinuousAt f 0) :
    Tendsto (fun n => ∫ x, f x ∂sourceDensityMeasure (sourceMollifier (ε n) (hε n)))
      atTop (𝓝 (f 0)) := by
  have ht : Tendsto (fun x : Plane => f (-x)) (𝓝 0) (𝓝 (f 0)) := by
    exact hc.tendsto.comp (by simpa only [neg_zero] using continuous_neg.tendsto (0 : Plane))
  have h := ContDiffBump.convolution_tendsto_right
    (μ := (volume : Measure Plane)) (φ := fun n => sourceBump (ε n) (hε n))
    (g := fun _ : ℕ => fun x : Plane => f (-x)) (k := fun _ => (0 : Plane))
    hlim (Eventually.of_forall (fun _ => (hf.comp measurable_neg).aestronglyMeasurable))
    (ht.comp tendsto_snd) tendsto_const_nhds
  have he (n : ℕ) : (∫ x, f x ∂sourceDensityMeasure (sourceMollifier (ε n) (hε n))) =
      ∫ x, sourceMollifier (ε n) (hε n) x • f x := by
    rw [sourceDensityMeasure,integral_withDensity_eq_integral_toReal_smul
      (sourceMollifier_smooth _ _).continuous.measurable.ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (sourceMollifier_nonneg _ _ _)]
  simp_rw [he]
  simpa only [convolution,ContinuousLinearMap.lsmul_apply,zero_sub,neg_neg,sourceMollifier] using h
theorem sourceMollification_test_tendsto (α : Measure Plane) [IsFiniteMeasure α]
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (f : Plane → ℝ) (hf : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C)
    (hc : ∀ᵐ y ∂α, ContinuousAt f y) :
    Tendsto (fun n => ∫ x, f x ∂(α ∗ sourceDensityMeasure (sourceMollifier (ε n) (hε n))))
      atTop (𝓝 (∫ x, f x ∂α)) := by
  let κ := fun n => sourceDensityMeasure (sourceMollifier (ε n) (hε n))
  have hi (n : ℕ) : Integrable f (α ∗ κ n) :=
    (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hb)
  have hm (n : ℕ) : AEStronglyMeasurable (fun y => ∫ z, f (y+z) ∂κ n) α :=
    ((hf.comp measurable_add).aestronglyMeasurable).integral_prod_right'
  have hbound (n : ℕ) : ∀ᵐ y ∂α, ‖∫ z, f (y+z) ∂κ n‖ ≤ C := by
    filter_upwards with y
    simpa using norm_integral_le_of_norm_le_const (μ := κ n)
      (Eventually.of_forall (fun z => hb (y+z)))
  have hpoint : ∀ᵐ y ∂α, Tendsto (fun n => ∫ z, f (y+z) ∂κ n) atTop (𝓝 (f y)) := by
    filter_upwards [hc] with y hy
    have hcont : ContinuousAt (fun z : Plane => f (y+z)) 0 := by
      exact hy.comp_of_eq (continuous_const.add continuous_id).continuousAt (add_zero y)
    simpa only [add_zero] using sourceMollifier_test_tendsto_at hε hlim
      (fun z => f (y+z)) (hf.comp (measurable_const.add measurable_id)) hcont
  have h := tendsto_integral_of_dominated_convergence (fun _ => C) hm (integrable_const C) hbound hpoint
  have he (n : ℕ) : (∫ x, f x ∂(α ∗ κ n)) = ∫ y, ∫ z, f (y+z) ∂κ n ∂α := integral_conv (hi n)
  change Tendsto (fun n => ∫ x, f x ∂(α ∗ κ n)) atTop (𝓝 (∫ x, f x ∂α))
  simp_rw [he]
  exact h
theorem continuousAt_sourceRadialUnit (x y : Plane) (hy : y ≠ x) :
    ContinuousAt (sourceRadialUnit x) y := by
  rw [ContinuousAt,tendsto_subtype_rng]
  change ContinuousAt (sourceRadialVector x) y
  have hd : ContinuousAt (fun z : Plane => z-x) y := (continuous_id.sub continuous_const).continuousAt
  have h := (hd.norm.inv₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy))).smul hd
  apply h.congr_of_eventuallyEq
  have hne : ∀ᶠ z in 𝓝 y, z ≠ x := isClosed_singleton.isOpen_compl.mem_nhds hy
  filter_upwards [hne] with z hz
  simp [sourceRadialVector,hz]
theorem sourceMollification_radial_test_tendsto (α : Measure Plane) [IsFiniteMeasure α]
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (x : Plane) (hx : ∀ᵐ y ∂α, y ≠ x) (F : BoundedContinuousFunction UnitCircle ℝ) :
    Tendsto (fun n => ∫ ω, F ω ∂(α ∗ sourceDensityMeasure (sourceMollifier (ε n) (hε n))).map
      (sourceRadialUnit x)) atTop (𝓝 (∫ ω, F ω ∂α.map (sourceRadialUnit x))) := by
  simp_rw [integral_map (measurable_sourceRadialUnit x).aemeasurable F.continuous.aestronglyMeasurable]
  exact sourceMollification_test_tendsto α hε hlim (fun y => F (sourceRadialUnit x y))
    (F.continuous.measurable.comp (measurable_sourceRadialUnit x))
    (fun y => F.norm_coe_le_norm _) (hx.mono (fun y hy =>
      F.continuous.continuousAt.comp (continuousAt_sourceRadialUnit x y hy)))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
theorem sourceTestNorm_lowerSemicontinuous {X : Type} [TopologicalSpace X]
    (γ : X → Measure UnitCircle) (q : ℝ)
    (hγ : ∀ F : BoundedContinuousFunction UnitCircle ℝ,
      Continuous (fun x => ∫ ω, F ω ∂γ x)) :
    LowerSemicontinuous (fun x => sourceTestNorm q (γ x)) := by
  unfold sourceTestNorm
  apply lowerSemicontinuous_biSup
  intro F _
  exact (ENNReal.continuous_ofReal.comp (hγ F).norm).lowerSemicontinuous
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
theorem sourceTestNorm_test_bound (γ : Measure UnitCircle) [IsFiniteMeasure γ]
    {q : ℝ} (hN : sourceTestNorm q γ ≠ ∞)
    (F : BoundedContinuousFunction UnitCircle ℝ) :
    ‖∫ ω, F ω ∂γ‖ ≤ (sourceTestNorm q γ).toReal *
      (eLpNorm F (ENNReal.ofReal q) sourceArcLength).toReal := by
  have hf : MemLp F (ENNReal.ofReal q) sourceArcLength :=
    (memLp_top_of_bound F.continuous.aestronglyMeasurable ‖F‖
      (Eventually.of_forall F.norm_coe_le_norm)).mono_exponent le_top
  have haux (a : ℝ) (ha : (eLpNorm F (ENNReal.ofReal q) sourceArcLength).toReal < a) :
      ‖∫ ω, F ω ∂γ‖ ≤ (sourceTestNorm q γ).toReal * a := by
    have ha0 : 0 < a := lt_of_le_of_lt ENNReal.toReal_nonneg ha
    let G : BoundedContinuousFunction UnitCircle ℝ := a⁻¹ • F
    have hG : eLpNorm G (ENNReal.ofReal q) sourceArcLength ≤ 1 := by
      change eLpNorm (a⁻¹ • (F : UnitCircle → ℝ)) _ _ ≤ _
      rw [eLpNorm_const_smul]
      have hn : eLpNorm F (ENNReal.ofReal q) sourceArcLength ≤ ENNReal.ofReal a :=
        (ENNReal.le_ofReal_iff_toReal_le hf.eLpNorm_ne_top ha0.le).mpr ha.le
      calc
        ‖a⁻¹‖ₑ * eLpNorm F (ENNReal.ofReal q) sourceArcLength ≤
            ENNReal.ofReal a⁻¹ * ENNReal.ofReal a := by
          rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha0)]
          exact mul_le_mul_right hn _
        _ = 1 := by rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha0.le), inv_mul_cancel₀ ha0.ne', ENNReal.ofReal_one]
    have hb : ENNReal.ofReal ‖∫ ω, G ω ∂γ‖ ≤ sourceTestNorm q γ :=
      le_iSup_of_le G (le_iSup_of_le hG le_rfl)
    have hb' := (ENNReal.ofReal_le_iff_le_toReal hN).mp hb
    change ‖∫ ω, a⁻¹ • F ω ∂γ‖ ≤ _ at hb'
    rw [integral_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha0)] at hb'
    calc
      ‖∫ ω, F ω ∂γ‖ = a * (a⁻¹ * ‖∫ ω, F ω ∂γ‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ ha0.ne', one_mul]
      _ ≤ a * (sourceTestNorm q γ).toReal := mul_le_mul_of_nonneg_left hb' ha0.le
      _ = _ := mul_comm _ _
  apply ge_of_tendsto (f := fun a : ℝ => (sourceTestNorm q γ).toReal * a)
    ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left
      (show 𝓝[>] (eLpNorm F (ENNReal.ofReal q) sourceArcLength).toReal ≤
        𝓝 (eLpNorm F (ENNReal.ofReal q) sourceArcLength).toReal from nhdsWithin_le_nhds))
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact haux a ha
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
theorem continuous_integral_Lp_of_le {X : Type} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] (hμν : μ ≤ ν)
    {q : ℝ≥0∞} (hq : 1 ≤ q) [Fact (1 ≤ q)] :
    Continuous (fun f : Lp ℝ q ν => ∫ x, f x ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro f
  have hmem (g : Lp ℝ q ν) : MemLp g q μ := (Lp.memLp g).mono_measure hμν
  have ht : Tendsto (fun g : Lp ℝ q ν => eLpNorm (⇑g - ⇑f) q ν) (𝓝 f) (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' id f).mp tendsto_id
  let C : ℝ≥0∞ := μ univ ^ (1 - 1 / q.toReal)
  have hC : C ≠ ∞ := by
    apply ENNReal.rpow_ne_top_of_nonneg _ (measure_ne_top μ univ)
    by_cases hqt : q = ∞
    · simp [hqt]
    · have hqr : 1 ≤ q.toReal := by exact_mod_cast (ENNReal.toReal_mono hqt hq)
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hqr)
  have htC : Tendsto (fun g : Lp ℝ q ν => eLpNorm (⇑g - ⇑f) q ν * C)
      (𝓝 f) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const ht (Or.inr hC)
  have ht1 : Tendsto (fun g : Lp ℝ q ν => eLpNorm (⇑g - ⇑f) 1 μ) (𝓝 f) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htC
    · exact fun _ => bot_le
    · intro g
      calc
        eLpNorm (⇑g - ⇑f) 1 μ ≤ eLpNorm (⇑g - ⇑f) q μ * C := by
          simpa [C] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq
            ((hmem g).sub (hmem f)).aestronglyMeasurable
        _ ≤ eLpNorm (⇑g - ⇑f) q ν * C :=
          mul_le_mul_left (eLpNorm_mono_measure _ hμν) _
  exact tendsto_integral_of_L1' f ((hmem f).integrable hq).aestronglyMeasurable
    (Eventually.of_forall (fun g => (hmem g).integrable hq)) ht1
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
theorem sourceTestNorm_measurable_test_bound (γ : Measure UnitCircle) [IsFiniteMeasure γ]
    {q : ℝ} (hq : 1 ≤ q) (hN : sourceTestNorm q γ ≠ ∞)
    (f : UnitCircle → ℝ) (hf : MemLp f (ENNReal.ofReal q) (γ + sourceArcLength)) :
    ‖∫ ω, f ω ∂γ‖ ≤ (sourceTestNorm q γ).toReal *
      (eLpNorm f (ENNReal.ofReal q) sourceArcLength).toReal := by
  let μ := γ + sourceArcLength
  let Q := ENNReal.ofReal q
  have hQ : 1 ≤ Q := by simpa [Q] using ENNReal.ofReal_le_ofReal hq
  let : Fact (1 ≤ Q) := ⟨hQ⟩
  have hγ : γ ≤ μ := le_add_of_nonneg_right bot_le
  have hν : sourceArcLength ≤ μ := le_add_of_nonneg_left bot_le
  have hν' : sourceArcLength ≤ (1 : ℝ≥0∞) • μ := by simpa using hν
  let R : Lp ℝ Q μ →L[ℝ] Lp ℝ Q sourceArcLength :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hν'
  have hR (g : Lp ℝ Q μ) : R g =ᵐ[sourceArcLength] g :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hν' g
  have hd := BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ (show Q ≠ ∞ from ENNReal.ofReal_ne_top)
  have hclosed : IsClosed {g : Lp ℝ Q μ | ‖∫ ω, g ω ∂γ‖ ≤
      (sourceTestNorm q γ).toReal * ‖R g‖} :=
    isClosed_le (continuous_integral_Lp_of_le γ μ hγ hQ).norm
      (continuous_const.mul R.continuous.norm)
  have hall (g : Lp ℝ Q μ) : ‖∫ ω, g ω ∂γ‖ ≤ (sourceTestNorm q γ).toReal * ‖R g‖ := by
    apply (hclosed.closure_subset_iff (s := Set.range (BoundedContinuousFunction.toLp Q μ ℝ))).mpr ?_ (hd g)
    rintro _ ⟨F, rfl⟩
    have hF := BoundedContinuousFunction.coeFn_toLp Q μ ℝ F
    have hi := integral_congr_ae (hγ.absolutelyContinuous.ae_eq hF)
    have hn : ‖R (BoundedContinuousFunction.toLp Q μ ℝ F)‖ =
        (eLpNorm F Q sourceArcLength).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae ((hR _).trans (hν.absolutelyContinuous.ae_eq hF))]
    change ‖∫ ω, (BoundedContinuousFunction.toLp Q μ ℝ F) ω ∂γ‖ ≤ _
    rw [hi, hn]
    exact sourceTestNorm_test_bound γ hN F
  have hg := hall (hf.toLp f)
  have he := hf.coeFn_toLp
  rw [integral_congr_ae (hγ.absolutelyContinuous.ae_eq he)] at hg
  have hn : ‖R (hf.toLp f)‖ = (eLpNorm f Q sourceArcLength).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae ((hR _).trans (hν.absolutelyContinuous.ae_eq he))]
  rwa [hn] at hg
theorem sourceTestNorm_absolutelyContinuous (γ : Measure UnitCircle) [IsFiniteMeasure γ]
    {q : ℝ} (hq : 1 ≤ q) (hN : sourceTestNorm q γ ≠ ∞) : γ ≪ sourceArcLength := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hνs
  let f : UnitCircle → ℝ := s.indicator (fun _ => 1)
  have hf : MemLp f (ENNReal.ofReal q) (γ + sourceArcLength) :=
    memLp_indicator_const _ hs _ (Or.inr (measure_ne_top _ _))
  have hb := sourceTestNorm_measurable_test_bound γ hq hN f hf
  have he : f =ᵐ[sourceArcLength] 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hνs] with x hx
    exact Set.indicator_of_notMem hx _
  rw [eLpNorm_congr_ae he, eLpNorm_zero, ENNReal.toReal_zero, mul_zero] at hb
  have hi : (∫ x, f x ∂γ) = (γ s).toReal := by
    simp [f, integral_indicator hs, measureReal_def]
  rw [hi, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] at hb
  exact ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hb ENNReal.toReal_nonneg)).resolve_right
    (measure_ne_top γ s)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
theorem exists_bounded_normalized_dual_density {X : Type} [MeasurableSpace X]
    (μ : Measure X) (F : X → ℝ≥0∞) (hF : Measurable F) {p q : ℝ}
    (hpq : p.HolderConjugate q)
    {B : ℝ≥0∞} (hB : B ≠ ∞) (hFB : ∀ x, F x ≤ B)
    (hN0 : (∫⁻ x, F x^p ∂μ) ≠ 0) (hNtop : (∫⁻ x, F x^p ∂μ) ≠ ∞) :
    ∃ h : X → ℝ≥0∞, Measurable h ∧ (∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x, h x ≤ C) ∧
      (∫⁻ x, h x^q ∂μ) = 1 ∧
      (∫⁻ x, F x*h x ∂μ) = (∫⁻ x, F x^p ∂μ)^(1/p) := by
  let N := ∫⁻ x, F x^p ∂μ
  let h : X → ℝ≥0∞ := fun x => F x^(p-1) * N^(-1/q)
  have hp1 : 0 < p-1 := sub_pos.mpr (Real.holderConjugate_iff.mp hpq).1
  have hc : N^(-1/q) ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero hN0 hNtop
  refine ⟨h, by dsimp [h]; fun_prop, ?_, ?_, ?_⟩
  · refine ⟨B^(p-1) * N^(-1/q), ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hp1.le hB) hc, ?_⟩
    intro x
    exact mul_le_mul_left (ENNReal.rpow_le_rpow (hFB x) hp1.le) _
  · have he (x : X) : h x^q = F x^p * N⁻¹ := by
      dsimp [h]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.nonneg,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,hpq.sub_one_mul_conj]
      rw [show (-1/q)*q = -1 by field_simp [hpq.symm.pos.ne'], ENNReal.rpow_neg_one]
    simp_rw [he]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hN0),
      ENNReal.mul_inv_cancel hN0 hNtop]
  · have he (x : X) : F x*h x = F x^p * N^(-1/q) := by
      dsimp [h]
      have hr := ENNReal.rpow_add_of_nonneg (x := F x) 1 (p-1) zero_le_one hp1.le
      rw [show (1 : ℝ)+(p-1)=p by ring, ENNReal.rpow_one] at hr
      rw [← mul_assoc, ← hr]
    simp_rw [he]
    rw [lintegral_mul_const' _ _ hc]
    change N * N^(-1/q) = N^(1/p)
    conv_lhs => lhs; rw [← ENNReal.rpow_one N]
    rw [← ENNReal.rpow_add _ _ hN0 hNtop]
    congr 1
    have ht := hpq.one_div_add_one_div
    norm_num at ht
    simp only [neg_div,one_div]
    linarith
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
theorem sourceTestNorm_bounded_density_lower (γ : Measure UnitCircle) [IsFiniteMeasure γ]
    {p q : ℝ} (hpq : p.HolderConjugate q) (hN : sourceTestNorm q γ ≠ ∞)
    (F : UnitCircle → ℝ≥0∞) (hF : Measurable F) {B : ℝ≥0∞}
    (hB : B ≠ ∞) (hFB : ∀ x, F x ≤ B)
    (hFR : ∀ᵐ x ∂sourceArcLength, F x ≤ γ.rnDeriv sourceArcLength x) :
    (∫⁻ x, F x^p ∂sourceArcLength)^(1/p) ≤ sourceTestNorm q γ := by
  have hq : 1 ≤ q := (Real.holderConjugate_iff.mp hpq.symm).1.le
  have hAC := sourceTestNorm_absolutelyContinuous γ hq hN
  have hmass : (∫⁻ x, F x^p ∂sourceArcLength) ≠ ∞ := by
    apply ne_of_lt
    calc
      (∫⁻ x, F x^p ∂sourceArcLength) ≤ ∫⁻ _, B^p ∂sourceArcLength :=
        lintegral_mono (fun x => ENNReal.rpow_le_rpow (hFB x) hpq.nonneg)
      _ < ∞ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_nonneg hpq.nonneg hB).lt_top
          (measure_lt_top sourceArcLength univ)
  by_cases hzero : (∫⁻ x, F x^p ∂sourceArcLength) = 0
  · rw [hzero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpq.pos)]
    exact bot_le
  obtain ⟨h, hh, ⟨C, hC, hhC⟩, hnorm, hpair⟩ :=
    exists_bounded_normalized_dual_density sourceArcLength F hF hpq hB hFB hzero hmass
  have hht (x : UnitCircle) : h x ≠ ∞ := ne_of_lt ((hhC x).trans_lt hC.lt_top)
  have hen (x : UnitCircle) : ‖(h x).toReal‖ₑ = h x := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hht x)]
  have hm : MemLp (fun x => (h x).toReal) (ENNReal.ofReal q) (γ + sourceArcLength) :=
    (memLp_top_of_bound hh.ennreal_toReal.aestronglyMeasurable C.toReal
      (Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono hC (hhC x)))).mono_exponent le_top
  have hn : eLpNorm (fun x => (h x).toReal) (ENNReal.ofReal q) sourceArcLength = 1 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
      ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hpq.symm.nonneg]
    simp_rw [hen]
    rw [hnorm, ENNReal.one_rpow]
  have hb := sourceTestNorm_measurable_test_bound γ hq hN (fun x => (h x).toReal) hm
  rw [hn, ENNReal.toReal_one, mul_one] at hb
  have hi : Integrable (fun x => (h x).toReal) γ :=
    (hm.mono_measure (le_add_of_nonneg_right bot_le)).integrable
      (by simpa using ENNReal.ofReal_le_ofReal hq)
  have hlin : (∫⁻ x, h x ∂γ) ≤ sourceTestNorm q γ := by
    have he : ENNReal.ofReal ‖∫ x, (h x).toReal ∂γ‖ = ∫⁻ x, h x ∂γ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => ENNReal.toReal_nonneg)),
        ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))]
      exact lintegral_congr (fun x => ENNReal.ofReal_toReal (hht x))
    rw [← he]
    exact (ENNReal.ofReal_le_iff_le_toReal hN).mpr hb
  rw [← hpair]
  calc
    (∫⁻ x, F x * h x ∂sourceArcLength) ≤
        ∫⁻ x, γ.rnDeriv sourceArcLength x * h x ∂sourceArcLength :=
      lintegral_mono_ae (hFR.mono (fun x hx => mul_le_mul_left hx _))
    _ = ∫⁻ x, h x ∂γ := by
      have he := lintegral_withDensity_eq_lintegral_mul sourceArcLength
        (Measure.measurable_rnDeriv γ sourceArcLength) hh
      rw [Measure.withDensity_rnDeriv_eq γ sourceArcLength hAC] at he
      exact he.symm
    _ ≤ _ := hlin
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
theorem sourceTestNorm_rnDeriv_eLpNorm_le (γ : Measure UnitCircle) [IsFiniteMeasure γ]
    {p q : ℝ} (hpq : p.HolderConjugate q) (hN : sourceTestNorm q γ ≠ ∞) :
    eLpNorm (fun x => (γ.rnDeriv sourceArcLength x).toReal) (ENNReal.ofReal p) sourceArcLength ≤
      sourceTestNorm q γ := by
  let R := γ.rnDeriv sourceArcLength
  let F : ℕ → UnitCircle → ℝ := fun n x => min (R x).toReal n
  have hm (n : ℕ) : Measurable (F n) :=
    (Measure.measurable_rnDeriv γ sourceArcLength).ennreal_toReal.min measurable_const
  have hpos (n : ℕ) (x : UnitCircle) : 0 ≤ F n x :=
    le_min ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hb (n : ℕ) : eLpNorm (F n) (ENNReal.ofReal p) sourceArcLength ≤ sourceTestNorm q γ := by
    have h := sourceTestNorm_bounded_density_lower γ hpq hN
      (fun x => ENNReal.ofReal (F n x)) (hm n).ennreal_ofReal ENNReal.ofReal_ne_top
      (fun x => ENNReal.ofReal_le_ofReal (min_le_right _ _))
      (Eventually.of_forall (fun x =>
        (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (ENNReal.ofReal_toReal_le)))
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hpq.pos).ne'
      ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hpq.nonneg]
    simpa only [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hpos n _)] using h
  apply Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (Eventually.of_forall hb)
    (fun index => (hm index).aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  obtain ⟨n, hn⟩ := exists_nat_ge (R x).toReal
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (min_eq_left (hn.trans (by exact_mod_cast hm))).symm
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
theorem sourceTestNorm_le_rnDeriv_norm (γ : Measure UnitCircle) [IsFiniteMeasure γ]
    {p q : ℝ} (hpq : p.HolderConjugate q) (hAC : γ ≪ sourceArcLength) :
    sourceTestNorm q γ ≤
      eLpNorm (fun x => (γ.rnDeriv sourceArcLength x).toReal) (ENNReal.ofReal p) sourceArcLength := by
  let R := γ.rnDeriv sourceArcLength
  have hm : Measurable R := Measure.measurable_rnDeriv _ _
  have hn : eLpNorm (fun x => (R x).toReal) (ENNReal.ofReal p) sourceArcLength =
      (∫⁻ x, R x^p ∂sourceArcLength)^(1/p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hpq.pos).ne'
      ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hpq.nonneg]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [Measure.rnDeriv_lt_top γ sourceArcLength] with x hx
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hx.ne]
  rw [hn]
  apply iSup_le
  intro F
  apply iSup_le
  intro hF
  have hG : Measurable (fun x => ‖F x‖ₑ) := F.continuous.enorm.measurable
  have hq : (∫⁻ x, ‖F x‖ₑ^q ∂sourceArcLength)^(1/q) ≤ 1 := by
    rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
      ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hpq.symm.nonneg] at hF
  have hb := enorm_integral_le_lintegral_enorm (μ := γ) (fun x => F x)
  rw [← ofReal_norm] at hb
  have he : (∫⁻ x, ‖F x‖ₑ ∂γ) = ∫⁻ x, R x * ‖F x‖ₑ ∂sourceArcLength := by
    have h := lintegral_withDensity_eq_lintegral_mul sourceArcLength hm hG
    rw [Measure.withDensity_rnDeriv_eq γ sourceArcLength hAC] at h
    exact h
  rw [he] at hb
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq sourceArcLength hpq hm.aemeasurable hG.aemeasurable
  exact hb.trans (hh.trans ((mul_le_mul_right hq _).trans_eq (mul_one _)))
theorem sourceTestNorm_eq_densityNorm (γ : Measure UnitCircle) [IsFiniteMeasure γ]
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    sourceTestNorm q γ = sourceDensityNorm p γ := by
  unfold sourceDensityNorm
  split_ifs with hAC
  · apply le_antisymm (sourceTestNorm_le_rnDeriv_norm γ hpq hAC)
    by_cases hN : sourceTestNorm q γ = ∞
    · rw [hN]; exact le_top
    · exact sourceTestNorm_rnDeriv_eLpNorm_le γ hpq hN
  · by_contra h
    exact hAC (sourceTestNorm_absolutelyContinuous γ
      (Real.holderConjugate_iff.mp hpq.symm).1.le h)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology
theorem sourceTestNorm_mono (γ δ : Measure UnitCircle) [IsFiniteMeasure δ]
    (hγδ : γ ≤ δ) (q : ℝ) : sourceTestNorm q γ ≤ sourceTestNorm q δ := by
  apply iSup_le; intro F; apply iSup_le; intro hF
  let G : BoundedContinuousFunction UnitCircle ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x => |F x|, F.continuous.abs⟩
  have hG : eLpNorm G (ENNReal.ofReal q) sourceArcLength ≤ 1 := by
    have he : eLpNorm G (ENNReal.ofReal q) sourceArcLength = eLpNorm F (ENNReal.ofReal q) sourceArcLength :=
      eLpNorm_congr_norm_ae
        (Eventually.of_forall (fun x => by simp [G, Real.norm_eq_abs]))
    rwa [he]
  have hi : Integrable G δ := (G.memLp_top (μ := δ)).integrable le_top
  have he : ENNReal.ofReal ‖∫ x, G x ∂δ‖ = ∫⁻ x, ‖F x‖ₑ ∂δ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun x => abs_nonneg (F x))),
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun x => abs_nonneg (F x)))]
    apply lintegral_congr
    intro x
    exact ofReal_norm (F x)
  calc
    ENNReal.ofReal ‖∫ x, F x ∂γ‖ ≤ ∫⁻ x, ‖F x‖ₑ ∂γ := by
      simpa only [ofReal_norm] using enorm_integral_le_lintegral_enorm (μ := γ) (fun x => F x)
    _ ≤ ∫⁻ x, ‖F x‖ₑ ∂δ := lintegral_mono' hγδ le_rfl
    _ = ENNReal.ofReal ‖∫ x, G x ∂δ‖ := he.symm
    _ ≤ sourceTestNorm q δ := le_iSup_of_le G (le_iSup_of_le hG le_rfl)
theorem sourceTestNorm_smul_le (γ : Measure UnitCircle) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (q : ℝ) : sourceTestNorm q (c • γ) ≤ c * sourceTestNorm q γ := by
  apply iSup_le; intro F; apply iSup_le; intro hF
  rw [integral_smul_measure, norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc]
  have hb : ENNReal.ofReal ‖∫ x, F x ∂γ‖ ≤ sourceTestNorm q γ :=
    le_iSup_of_le F (le_iSup_of_le hF le_rfl)
  exact mul_le_mul_right hb c
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
theorem measurable_sourceAngularMoment (U : ℝ × UnitCircle → ℂ) (hU : Measurable U) :
    Measurable (sourceAngularMoment U) := (hU.enorm.pow_const 2).lintegral_prod_right'
theorem sourceAngularH_two_profile (a v : ℝ) (Ψ : ℝ → ℝ)
    (U V : ℝ × UnitCircle → ℂ) (hU : Measurable U) (hV : Measurable V) :
    sourceAngularH a v Ψ U V ≤
      (sourceAngularH a v Ψ U U)^(1/2 : ℝ) * (sourceAngularH a v Ψ V V)^(1/2 : ℝ) := by
  let C := ENNReal.ofReal ((2:ℝ)^(2*(v-a)))
  have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)).ne'
  have hCt : C ≠ ∞ := ENNReal.ofReal_ne_top
  have hCs : C^(1/2 : ℝ)*C^(1/2 : ℝ) = C := by
    rw [← ENNReal.rpow_add _ _ hC0 hCt]
    norm_num
  have hpq : (2:ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (sourceAngularShellMeasure v Ψ) hpq
    (measurable_sourceAngularMoment U hU).aemeasurable
    (measurable_sourceAngularMoment V hV).aemeasurable
  simp only [ENNReal.rpow_two, pow_two] at hh
  unfold sourceAngularH
  change C * _ ≤ (C * _)^(1/2 : ℝ) * (C * _)^(1/2 : ℝ)
  apply (mul_le_mul_right hh C).trans_eq
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
  calc
    _ = (C^(1/2 : ℝ)*C^(1/2 : ℝ)) * _ := by rw [hCs]
    _ = _ := by ac_rfl
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
theorem measurable_sourceAngularTransform (ρ : Measure Plane) [IsFiniteMeasure ρ]
    (X : Set Plane) (M : ℝ) (b : Plane → UnitCircle → ℂ)
    (hb : Measurable (fun z : Plane × UnitCircle => b z.1 z.2)) :
    Measurable (fun z : ℝ × UnitCircle => sourceAngularTransform ρ X M b z.1 z.2) := by
  have hf : Measurable (fun z : (ℝ × UnitCircle) × Plane =>
      Complex.exp (Complex.I * (z.1.1 : ℂ) * (inner ℝ (z.1.2 : Plane) z.2 : ℂ)) * b z.2 z.1.2) := by
    apply Measurable.mul
    · fun_prop
    · exact hb.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hi := (hf.stronglyMeasurable.integral_prod_right' (ν := ρ.restrict X)).measurable
  exact (measurable_const (a := (M⁻¹ : ℝ))).smul hi
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff Topology
 theorem iteratedDeriv_tsupport {f : ℝ → ℝ} (j : ℕ) :
    tsupport (iteratedDeriv j f) ⊆ tsupport f := by
  induction j with
  | zero => simp
  | succ j ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih
 theorem product_iteratedDeriv_support {ι : Type} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℝ → ℝ) {b : ι} (hb : b ∈ S) (j : ℕ) :
    tsupport (iteratedDeriv j (fun x => ∏ i ∈ S, f i x)) ⊆ tsupport (f b) := by
  apply (iteratedDeriv_tsupport j).trans
  have he : (fun x => ∏ i ∈ S, f i x) =
      fun x => f b x * ∏ i ∈ S.erase b, f i x := by
    funext x
    exact (Finset.mul_prod_erase S (fun i => f i x) hb).symm
  rw [he]
  exact tsupport_mul_subset_left
 theorem iteratedDeriv_product_bound {ι : Type} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℝ → ℝ) (c : ι → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (J : ℕ) (hc : ∀ i ∈ S, 0 ≤ c i)
    (hf : ∀ i ∈ S, ContDiff ℝ ∞ (f i))
    (hb : ∀ i ∈ S, ∀ n ≤ J, ∀ x, ‖iteratedDeriv n (f i) x‖ ≤ c i * d^n) :
    ∀ j ≤ J, ∀ x, ‖iteratedDeriv j (fun x => ∏ i ∈ S, f i x) x‖ ≤
      (∏ i ∈ S, c i) * ((S.card:ℝ)*d)^j := by
  induction S using Finset.induction_on with
  | empty =>
    intro j hj x
    cases j with
    | zero => simp
    | succ j => simp [iteratedDeriv_const]
  | @insert a S ha ih =>
    have hcS : ∀ i ∈ S, 0 ≤ c i := fun i hi => hc i (Finset.mem_insert_of_mem hi)
    have hfS : ∀ i ∈ S, ContDiff ℝ ∞ (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hbS := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have ih := ih hcS hfS hbS
    intro j hj x
    have hfa : ContDiffAt ℝ j (f a) x :=
      ((hf a (Finset.mem_insert_self _ _)).of_le (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))).contDiffAt
    have hfp : ContDiffAt ℝ j (fun x => ∏ i ∈ S, f i x) x :=
      ((contDiff_prod fun i hi => hfS i hi).of_le (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))).contDiffAt
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    rw [iteratedDeriv_fun_mul hfa hfp]
    calc
      _ ≤ ∑ k ∈ Finset.range (j+1),
          (j.choose k:ℝ) * (c a*d^k) * ((∏ i ∈ S, c i)*((S.card:ℝ)*d)^(j-k)) := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro k hk
        have hk : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        simp only [norm_mul, Real.norm_natCast]
        have hca := hc a (Finset.mem_insert_self _ _)
        gcongr
        · exact hb a (Finset.mem_insert_self _ _) k (hk.trans hj) x
        · exact ih (j-k) ((Nat.sub_le _ _).trans hj) x
      _ = (c a * ∏ i ∈ S, c i) * (d+(S.card:ℝ)*d)^j := by
        rw [add_pow, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = _ := by congr 2; ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem cos_strip_near_zero {x c t : ℝ} (hc : Real.cos c = 0)
    (hs : |Real.sin c| = 1) (hnear : |x-c| ≤ Real.pi/2)
    (ht : |Real.cos x| ≤ t) : |x-c| ≤ Real.pi/2*t := by
  have hh := Real.mul_abs_le_abs_sin hnear
  have he : |Real.sin (x-c)| = |Real.cos x| := by
    rw [Real.sin_sub,hc,mul_zero,zero_sub,abs_neg,abs_mul,hs,mul_one]
  rw [he] at hh
  have hp := Real.pi_pos
  have hi : (2/Real.pi:ℝ)*Real.pi = 2 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_right (hh.trans ht) hp.le]
theorem cos_strip_four_intervals {x t : ℝ} (hx : -Real.pi ≤ x ∧ x ≤ 3*Real.pi)
    (ht : |Real.cos x| ≤ t) :
    |x-(-Real.pi/2)| ≤ Real.pi/2*t ∨
    |x-(Real.pi/2)| ≤ Real.pi/2*t ∨
    |x-(Real.pi/2+Real.pi)| ≤ Real.pi/2*t ∨
    |x-(Real.pi/2+2*Real.pi)| ≤ Real.pi/2*t := by
  have hp := Real.pi_pos
  by_cases h0 : x ≤ 0
  · left
    apply cos_strip_near_zero _ _ _ ht
    · simp [neg_div,Real.cos_neg]
    · simp [neg_div,Real.sin_neg]
    · rw [abs_le]; constructor <;> linarith
  by_cases h1 : x ≤ Real.pi
  · right; left
    apply cos_strip_near_zero (by simp) (by simp) _ ht
    rw [abs_le]; constructor <;> linarith
  by_cases h2 : x ≤ 2*Real.pi
  · right; right; left
    apply cos_strip_near_zero (by simp) (by simp) _ ht
    rw [abs_le]; constructor <;> linarith
  · right; right; right
    apply cos_strip_near_zero (by simp) (by simp) _ ht
    rw [abs_le]; constructor <;> linarith
theorem volume_cos_strip {a t : ℝ} (ha : -Real.pi ≤ a ∧ a ≤ Real.pi) (ht : 0 ≤ t) :
    volume {θ : ℝ | θ ∈ Ioc 0 (2*Real.pi) ∧ |Real.cos (θ-a)| ≤ t} ≤
      ENNReal.ofReal (4*Real.pi*t) := by
  let r := Real.pi/2*t
  let c0 := a-Real.pi/2
  let c1 := a+Real.pi/2
  let c2 := a+(Real.pi/2+Real.pi)
  let c3 := a+(Real.pi/2+2*Real.pi)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hsub : {θ : ℝ | θ ∈ Ioc 0 (2*Real.pi) ∧ |Real.cos (θ-a)| ≤ t} ⊆
      Icc (c0-r) (c0+r) ∪ Icc (c1-r) (c1+r) ∪
      Icc (c2-r) (c2+r) ∪ Icc (c3-r) (c3+r) := by
    intro θ hθ
    have hx : -Real.pi ≤ θ-a ∧ θ-a ≤ 3*Real.pi := by
      obtain ⟨⟨h0,h1⟩,hs⟩ := hθ
      constructor <;> linarith [Real.pi_pos]
    rcases cos_strip_four_intervals hx hθ.2 with h|h|h|h
    · left; left; left
      rw [abs_le] at h
      dsimp [c0,r]; constructor <;> linarith
    · left; left; right
      rw [abs_le] at h
      dsimp [c1,r]; constructor <;> linarith
    · left; right
      rw [abs_le] at h
      dsimp [c2,r]; constructor <;> linarith
    · right
      rw [abs_le] at h
      dsimp [c3,r]; constructor <;> linarith
  calc
    _ ≤ volume (Icc (c0-r) (c0+r) ∪ Icc (c1-r) (c1+r) ∪
        Icc (c2-r) (c2+r) ∪ Icc (c3-r) (c3+r)) := measure_mono hsub
    _ ≤ ((volume (Icc (c0-r) (c0+r))+volume (Icc (c1-r) (c1+r)))+
        volume (Icc (c2-r) (c2+r)))+volume (Icc (c3-r) (c3+r)) := by
      apply (measure_union_le _ _).trans
      gcongr
      apply (measure_union_le _ _).trans
      gcongr
      exact measure_union_le _ _
    _ = ENNReal.ofReal (4*Real.pi*t) := by
      simp only [Real.volume_Icc]
      have he (c : ℝ) : c+r-(c-r) = 2*r := by ring
      simp only [he]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp [r]
      ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
theorem prefixFiber_zero (C : Finset CellPath) : prefixFiber C 0 [] = C := by
  classical
  simp [prefixFiber]
theorem prefixFiber_leaf {N : ℕ} {C : Finset CellPath} (hC : C ⊆ dyadicPaths N)
    {p : CellPath} (hp : p ∈ C) : prefixFiber C N p = {p} := by
  classical
  ext q
  have hlen {path : CellPath} (hpath : path ∈ C) : path.length = N :=
    (mem_dyadicPaths N path).mp (hC hpath)
  simp only [prefixFiber, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hq,he⟩
    simpa only [← hlen hq, List.take_length] using he
  · intro he; subst q
    exact ⟨hp,by rw [← hlen hp,List.take_length]⟩
theorem prefixChildren_mem_image {C : Finset CellPath} {a b : ℕ} {P q : CellPath}
    (hq : q ∈ prefixChildren C a b P) : q ∈ C.image (List.take b) := by
  classical
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
  exact Finset.mem_image.mpr ⟨r,(Finset.mem_filter.mp hr).1,rfl⟩
theorem prefixFiber_parent_filter {C : Finset CellPath} {a b : ℕ} (hab : a ≤ b)
    {P c : CellPath} (hc : c ∈ prefixChildren C a b P) :
    (prefixFiber C a P).filter (fun q => q.take b = c) = prefixFiber C b c := by
  classical
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hc
  have hr := (Finset.mem_filter.mp hr).2
  ext q
  simp only [prefixFiber, Finset.mem_filter]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hq,he⟩
    exact ⟨⟨hq,(take_eq_of_take_eq hab he).trans hr⟩,he⟩
theorem prefixFiber_card_sum {C : Finset CellPath} {a b : ℕ} (hab : a ≤ b)
    (P : CellPath) :
    (prefixFiber C a P).card =
      ∑ c ∈ prefixChildren C a b P, (prefixFiber C b c).card := by
  classical
  rw [Finset.card_eq_sum_card_image (List.take b) (prefixFiber C a P)]
  apply Finset.sum_congr rfl
  intro c hc
  rw [prefixFiber_parent_filter hab hc]
theorem prefixFiber_count_bounds {C : Finset CellPath} {a b lo hi B : ℕ}
    (hab : a ≤ b) (P : CellPath)
    (hbranch : B ≤ (prefixChildren C a b P).card ∧ (prefixChildren C a b P).card ≤ 2*B)
    (hchild : ∀ c ∈ prefixChildren C a b P,
      lo ≤ (prefixFiber C b c).card ∧ (prefixFiber C b c).card ≤ hi) :
    B*lo ≤ (prefixFiber C a P).card ∧ (prefixFiber C a P).card ≤ 2*B*hi := by
  classical
  rw [prefixFiber_card_sum hab]
  constructor
  · calc
      B*lo ≤ (prefixChildren C a b P).card*lo := Nat.mul_le_mul_right _ hbranch.1
      _ = ∑ _c ∈ prefixChildren C a b P, lo := by simp
      _ ≤ _ := Finset.sum_le_sum (fun c hc => (hchild c hc).1)
  · calc
      _ ≤ ∑ _c ∈ prefixChildren C a b P, hi := Finset.sum_le_sum (fun c hc => (hchild c hc).2)
      _ = (prefixChildren C a b P).card*hi := by simp
      _ ≤ 2*B*hi := Nat.mul_le_mul_right _ hbranch.2
theorem prefixChildren_class_eq (L : Finset CellPath) (F : CellPath → List ℕ)
    (a b : ℕ) {T : List ℕ} {p : CellPath} (hp : p ∈ classLeaves L F T) :
    prefixChildren (classLeaves L F T) a b (p.take a) = labeledChildren L F a b p := by
  classical
  have hFp := (Finset.mem_filter.mp hp).2
  apply congrArg (Finset.image (List.take b))
  ext q
  simp only [prefixFiber, classLeaves, Finset.mem_filter, hFp]
  tauto
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
theorem blockBin_pos (L : Finset CellPath) (F : CellPath → List ℕ)
    (N B i : ℕ) (p : CellPath) : 0 < blockBin L F N B i p := by
  unfold blockBin; positivity
theorem blockProduct_pos (L : Finset CellPath) (F : CellPath → List ℕ)
    (N B i : ℕ) (p : CellPath) : 0 < blockProduct L F N B i p := by
  exact Finset.prod_pos (fun j _ => blockBin_pos L F N B j p)
theorem blockClass_child_bounds (L : Finset CellPath) (N B : ℕ) (f : CellPath → List ℕ)
    {K i : ℕ} (hi : i < K) (p : CellPath)
    {P : CellPath}
    (hP : P ∈ (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)).image
      (List.take (blockDepth N B (i+1)))) :
    let F := blockLabel L N B f K
    let C := classLeaves L F (F p)
    blockBin L F N B i p ≤ (prefixChildren C (blockDepth N B (i+1)) (blockDepth N B i) P).card ∧
      (prefixChildren C (blockDepth N B (i+1)) (blockDepth N B i) P).card ≤ 2*blockBin L F N B i p := by
  classical
  dsimp only
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hP
  rw [prefixChildren_class_eq L _ _ _ hq]
  have hqL := (Finset.mem_filter.mp hq).1
  have hclass := (Finset.mem_filter.mp hq).2
  unfold blockBin
  rw [block_final_bin_eq L N B f hi hclass.symm]
  have hpos := Finset.card_pos.mpr (labeledChildren_nonempty
    (blockLabel L N B f K) (blockDepth N B (i+1)) (blockDepth N B i) hqL)
  refine ⟨Nat.pow_log_le_self 2 (Nat.ne_of_gt hpos), ?_⟩
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2)
    (labeledChildren L (blockLabel L N B f K) (blockDepth N B (i+1)) (blockDepth N B i) q).card
  simpa only [pow_succ, Nat.mul_comm] using hu.le
theorem blockClass_leaf_count {N : ℕ} {L : Finset CellPath} (hL : L ⊆ dyadicPaths N)
    (B : ℕ) (f : CellPath → List ℕ) (K : ℕ) (p : CellPath)
    {i : ℕ} (hi : i ≤ K) {P : CellPath}
    (hP : P ∈ (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)).image
      (List.take (blockDepth N B i))) :
    let F := blockLabel L N B f K
    let C := classLeaves L F (F p)
    blockProduct L F N B i p ≤ (prefixFiber C (blockDepth N B i) P).card ∧
      (prefixFiber C (blockDepth N B i) P).card ≤ 2^i * blockProduct L F N B i p := by
  classical
  let F := blockLabel L N B f K
  let C := classLeaves L F (F p)
  have hC : C ⊆ dyadicPaths N := fun q hq => hL (Finset.mem_filter.mp hq).1
  change blockProduct L F N B i p ≤ (prefixFiber C (blockDepth N B i) P).card ∧
    (prefixFiber C (blockDepth N B i) P).card ≤ 2^i * blockProduct L F N B i p
  change P ∈ C.image (List.take (blockDepth N B i)) at hP
  induction i generalizing P with
  | zero =>
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hP
    have hlen : q.length = N := (mem_dyadicPaths _ _).mp (hC hq)
    simp only [blockDepth, Nat.zero_mul, Nat.sub_zero, ← hlen, List.take_length]
    rw [show q.length = N from hlen, prefixFiber_leaf hC hq]
    simp [blockProduct]
  | succ i ih =>
    have hb := blockClass_child_bounds L N B f (by omega : i < K) p hP
    have hc := prefixFiber_count_bounds (blockDepth_antitone N B (Nat.le_succ i)) P hb
      (fun c hc => ih (by omega) (prefixChildren_mem_image hc))
    dsimp only [blockProduct] at hc ⊢
    rw [Finset.prod_range_succ]
    constructor
    · simpa only [Nat.mul_comm] using hc.1
    · have hh := hc.2
      convert hh using 1 <;> (first | rfl | ring)
theorem blockClass_root_count {N : ℕ} {L : Finset CellPath} (hL : L ⊆ dyadicPaths N)
    {B : ℕ} (hB : 0 < B) (f : CellPath → List ℕ) {p : CellPath} (hp : p ∈ L) :
    let K := N/B+1
    let F := blockLabel L N B f K
    let C := classLeaves L F (F p)
    blockProduct L F N B K p ≤ C.card ∧ C.card ≤ 2^K * blockProduct L F N B K p := by
  classical
  have hpC : p ∈ classLeaves L (blockLabel L N B f (N/B+1)) (blockLabel L N B f (N/B+1) p) := by
    simp [classLeaves,hp]
  have hc := blockClass_leaf_count hL B f (N/B+1) p (le_refl (N/B+1))
    (P := []) (by rw [blockDepth_terminal N hB]; exact Finset.mem_image.mpr ⟨p,hpC,rfl⟩)
  simpa only [blockDepth_terminal N hB, prefixFiber_zero] using hc
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
theorem intervalRamp_increment {a b u v : ℝ} (hab : a ≤ b) (huv : u ≤ v) :
    0 ≤ intervalRamp a b v - intervalRamp a b u ∧
      intervalRamp a b v - intervalRamp a b u ≤ v-u := by
  unfold intervalRamp
  simp only [min_def]
  split_ifs <;> constructor <;> linarith
theorem finiteRampProfile_continuous (d c : ℕ → ℝ) (K : ℕ) :
    Continuous (finiteRampProfile d c K) := by
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul ((continuous_id.min continuous_const).sub
    (continuous_id.min continuous_const))
theorem intervalRamp_sum (d : ℕ → ℝ) (K : ℕ) (u : ℝ) :
    (∑ i ∈ Finset.range K, intervalRamp (d (i+1)) (d i) u) = min u (d 0)-min u (d K) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ,ih]; unfold intervalRamp; ring
theorem finiteRampProfile_zero (d c : ℕ → ℝ) (K : ℕ) (hd : ∀ i, 0 ≤ d i) :
    finiteRampProfile d c K 0 = 0 := by
  simp [finiteRampProfile,intervalRamp, min_eq_left (hd _)]
theorem finiteRampProfile_increment (d c : ℕ → ℝ) (K : ℕ) {N C u v : ℝ}
    (hd : Antitone d) (h0 : d 0 = N) (hK : d K = 0)
    (hc : ∀ i < K, 0 ≤ c i ∧ c i ≤ C)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ N) :
    0 ≤ finiteRampProfile d c K v - finiteRampProfile d c K u ∧
      finiteRampProfile d c K v - finiteRampProfile d c K u ≤ C*(v-u) := by
  have he : finiteRampProfile d c K v - finiteRampProfile d c K u =
      ∑ i ∈ Finset.range K, c i * (intervalRamp (d (i+1)) (d i) v -
        intervalRamp (d (i+1)) (d i) u) := by
    simp only [finiteRampProfile, ← Finset.sum_sub_distrib, mul_sub]
  rw [he]
  have hr (i : ℕ) := intervalRamp_increment (hd (Nat.le_succ i)) huv
  constructor
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (hc i (Finset.mem_range.mp hi)).1 (hr i).1
  · calc
      _ ≤ ∑ i ∈ Finset.range K, C * (intervalRamp (d (i+1)) (d i) v -
          intervalRamp (d (i+1)) (d i) u) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
          (hc i (Finset.mem_range.mp hi)).2 (hr i).1
      _ = C*(v-u) := by
        rw [← Finset.mul_sum,Finset.sum_sub_distrib,intervalRamp_sum,intervalRamp_sum,h0,hK]
        rw [min_eq_left hv,min_eq_right (hu.trans huv),min_eq_left (huv.trans hv),min_eq_right hu]
        ring
theorem blockSlope_bounds {N : ℕ} (hN : 0 < N) {L : Finset CellPath}
    (hL : L ⊆ dyadicPaths N) (F : CellPath → List ℕ) (B i : ℕ) (p : CellPath) :
    0 ≤ blockSlope L F N B i p ∧ blockSlope L F N B i p ≤ 2/(N:ℝ) := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hd := blockDepth_antitone N B (Nat.le_succ i)
  have hd' : (blockDepth N B (i+1):ℝ) ≤ (blockDepth N B i:ℝ) := by exact_mod_cast hd
  have hb := child_bin_le hd (Nat.sub_le _ _) hL F p
  have hb' : (Nat.log 2 (labeledChildren L F (blockDepth N B (i+1))
      (blockDepth N B i) p).card:ℝ) ≤ 2*((blockDepth N B i:ℝ)-(blockDepth N B (i+1):ℝ)) := by
    have hbR : (Nat.log 2 (labeledChildren L F (blockDepth N B (i+1))
        (blockDepth N B i) p).card:ℝ) ≤ ((2*(blockDepth N B i-blockDepth N B (i+1)):ℕ):ℝ) := by
      exact_mod_cast hb
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hd] using hbR
  unfold blockSlope
  constructor
  · positivity
  · by_cases he : (blockDepth N B i:ℝ)-(blockDepth N B (i+1):ℝ) = 0
    · rw [he,div_zero]; positivity
    · have hp : 0 < (blockDepth N B i:ℝ)-(blockDepth N B (i+1):ℝ) := lt_of_le_of_ne (sub_nonneg.mpr hd') (Ne.symm he)
      apply (div_le_iff₀ hp).mpr
      apply (div_le_iff₀ hN').mpr
      have heq : 2/(N:ℝ)*((blockDepth N B i:ℝ)-(blockDepth N B (i+1):ℝ))*(N:ℝ) =
          2*((blockDepth N B i:ℝ)-(blockDepth N B (i+1):ℝ)) := by
        field_simp [hN'.ne']
      rw [heq]
      exact hb'
theorem regularizedProfile_continuous (L : Finset CellPath) (F : CellPath → List ℕ)
    (N B K : ℕ) (p : CellPath) : Continuous (regularizedProfile L F N B K p) :=
  finiteRampProfile_continuous _ _ _
theorem regularizedProfile_zero (L : Finset CellPath) (F : CellPath → List ℕ)
    (N B K : ℕ) (p : CellPath) : regularizedProfile L F N B K p 0 = 0 :=
  finiteRampProfile_zero _ _ _ (fun _ => Nat.cast_nonneg _)
theorem regularizedProfile_increment {N : ℕ} (hN : 0 < N) {L : Finset CellPath}
    (hL : L ⊆ dyadicPaths N) (F : CellPath → List ℕ) {B : ℕ} (hB : 0 < B)
    (p : CellPath) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ N) :
    0 ≤ regularizedProfile L F N B (N/B+1) p v - regularizedProfile L F N B (N/B+1) p u ∧
      regularizedProfile L F N B (N/B+1) p v - regularizedProfile L F N B (N/B+1) p u ≤
        2*(v-u)/(N:ℝ) := by
  have hh := finiteRampProfile_increment (fun i => (blockDepth N B i:ℝ))
    (fun i => blockSlope L F N B i p) (N/B+1)
    (fun _ _ h => Nat.cast_le.mpr (blockDepth_antitone N B h)) (by simp [blockDepth])
    (by simp [blockDepth_terminal N hB]) (fun i _ => blockSlope_bounds hN hL F B i p) hu huv hv
  simpa only [regularizedProfile, div_mul_eq_mul_div] using hh
theorem regularizedProfile_adjusted_increment {N : ℕ} (hN : 0 < N) {L : Finset CellPath}
    (hL : L ⊆ dyadicPaths N) (F : CellPath → List ℕ) {B : ℕ} (hB : 0 < B)
    (p : CellPath) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ N) :
    |(regularizedProfile L F N B (N/B+1) p v-v/(N:ℝ))-
      (regularizedProfile L F N B (N/B+1) p u-u/(N:ℝ))| ≤ (v-u)/(N:ℝ) := by
  have hh := regularizedProfile_increment hN hL F hB p hu huv hv
  apply abs_le.mpr
  constructor <;> simp only [sub_div,mul_div_assoc] at * <;> linarith
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
theorem intervalRamp_at_upper {a b : ℝ} (hab : a ≤ b) : intervalRamp a b b = b-a := by
  simp [intervalRamp,min_eq_right hab]
theorem intervalRamp_at_lower {a b : ℝ} (hab : a ≤ b) : intervalRamp a b a = 0 := by
  simp [intervalRamp,min_eq_left hab]
theorem intervalRamp_of_le {a b u : ℝ} (hab : a ≤ b) (hu : u ≤ a) : intervalRamp a b u = 0 := by
  simp [intervalRamp,min_eq_left hu,min_eq_left (hu.trans hab)]
theorem intervalRamp_of_ge {a b u : ℝ} (hab : a ≤ b) (hu : b ≤ u) : intervalRamp a b u = b-a := by
  simp [intervalRamp,min_eq_right hu,min_eq_right (hab.trans hu)]
theorem finiteRampProfile_block_difference (d c : ℕ → ℝ) (hd : Antitone d)
    {K i : ℕ} (hi : i < K) :
    finiteRampProfile d c K (d i) - finiteRampProfile d c K (d (i+1)) =
      c i*(d i-d (i+1)) := by
  classical
  simp only [finiteRampProfile, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · rw [intervalRamp_at_upper (hd (Nat.le_succ i)), intervalRamp_at_lower (hd (Nat.le_succ i))]
    ring
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [intervalRamp_of_le (hd (Nat.le_succ j)) (hd (by omega : j+1 ≤ i)),
        intervalRamp_of_le (hd (Nat.le_succ j)) (hd (by omega : j+1 ≤ i+1))]
      ring
    · rw [intervalRamp_of_ge (hd (Nat.le_succ j)) (hd (by omega : i ≤ j)),
        intervalRamp_of_ge (hd (Nat.le_succ j)) (hd (by omega : i+1 ≤ j))]
      ring
  · intro h; exact (h (Finset.mem_range.mpr hi)).elim
theorem finiteRampProfile_knots_telescope (d c : ℕ → ℝ) (hd : Antitone d)
    {K i : ℕ} (hi : i ≤ K) :
    (∑ j ∈ Finset.range i, c j*(d j-d (j+1))) =
      finiteRampProfile d c K (d 0) - finiteRampProfile d c K (d i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ,ih (by omega)]
    rw [← finiteRampProfile_block_difference d c hd (by omega : i < K)]
    ring
theorem blockSlope_mul_gap {N : ℕ} {L : Finset CellPath} (hL : L ⊆ dyadicPaths N)
    (F : CellPath → List ℕ) (B i : ℕ) (p : CellPath) :
    blockSlope L F N B i p * ((blockDepth N B i:ℝ)-(blockDepth N B (i+1):ℝ)) =
      (Nat.log 2 (labeledChildren L F (blockDepth N B (i+1)) (blockDepth N B i) p).card:ℝ)/(N:ℝ) := by
  have hd := blockDepth_antitone N B (Nat.le_succ i)
  have hb := child_bin_le hd (Nat.sub_le _ _) hL F p
  by_cases he : (blockDepth N B i:ℝ)-(blockDepth N B (i+1):ℝ) = 0
  · have he' : blockDepth N B i = blockDepth N B (i+1) := by exact_mod_cast sub_eq_zero.mp he
    have hk : Nat.log 2 (labeledChildren L F (blockDepth N B (i+1)) (blockDepth N B i) p).card = 0 := by
      exact Nat.eq_zero_of_le_zero (hb.trans_eq (by rw [he',Nat.sub_self,Nat.mul_zero]))
    simp [blockSlope,hk]
  · unfold blockSlope
    exact div_mul_cancel₀ _ he
theorem blockProduct_eq_pow (L : Finset CellPath) (F : CellPath → List ℕ)
    (N B i : ℕ) (p : CellPath) : blockProduct L F N B i p = 2 ^ blockLogProduct L F N B i p := by
  unfold blockProduct blockBin blockLogProduct
  rw [← Finset.prod_pow_eq_pow_sum]
theorem regularizedProfile_grid {N : ℕ} {L : Finset CellPath} (hL : L ⊆ dyadicPaths N)
    (F : CellPath → List ℕ) {B : ℕ} (hB : 0 < B) (p : CellPath)
    {i : ℕ} (hi : i ≤ N/B+1) :
    regularizedProfile L F N B (N/B+1) p (blockDepth N B i) =
      ((blockLogProduct L F N B (N/B+1) p:ℝ)-(blockLogProduct L F N B i p:ℝ))/(N:ℝ) := by
  let d := fun i => (blockDepth N B i:ℝ)
  let c := fun i => blockSlope L F N B i p
  have hd : Antitone d := fun _ _ h => Nat.cast_le.mpr (blockDepth_antitone N B h)
  have htel (j : ℕ) (hj : j ≤ N/B+1) := finiteRampProfile_knots_telescope d c hd hj
  have hsum (j : ℕ) : (∑ k ∈ Finset.range j, c k*(d k-d (k+1))) =
      (blockLogProduct L F N B j p:ℝ)/(N:ℝ) := by
    unfold c d
    simp only [blockSlope_mul_gap hL F B _ p, ← Finset.sum_div, blockLogProduct, Nat.cast_sum]
  have hi' := htel i hi
  have hK := htel (N/B+1) le_rfl
  rw [hsum] at hi' hK
  have hz : finiteRampProfile d c (N/B+1) (d (N/B+1)) = 0 := by
    change regularizedProfile L F N B (N/B+1) p _ = 0
    rw [show d (N/B+1) = 0 by simp [d,blockDepth_terminal N hB], regularizedProfile_zero]
  rw [hz] at hK
  change finiteRampProfile d c (N/B+1) (d i) = _
  rw [sub_div]
  linarith
theorem regularizedProfile_reference_grid {N : ℕ} (hN : 0 < N)
    {L : Finset CellPath} (hL : L ⊆ dyadicPaths N)
    (F : CellPath → List ℕ) {B : ℕ} (hB : 0 < B) (p : CellPath)
    {i : ℕ} (hi : i ≤ N/B+1) :
    ((2:ℝ)^N) ^ (-regularizedProfile L F N B (N/B+1) p (blockDepth N B i)) =
      (blockProduct L F N B i p:ℝ)/(blockProduct L F N B (N/B+1) p:ℝ) := by
  rw [regularizedProfile_grid hL F hB p hi, blockProduct_eq_pow,blockProduct_eq_pow]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  rw [← Real.rpow_natCast (2:ℝ) N, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : (N:ℝ) * -(((blockLogProduct L F N B (N/B+1) p:ℝ)-(blockLogProduct L F N B i p:ℝ))/(N:ℝ)) =
      (blockLogProduct L F N B i p:ℝ)-(blockLogProduct L F N B (N/B+1) p:ℝ) := by field_simp; ring
  rw [he,Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_natCast,Real.rpow_natCast]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem DyadicSquare.descendant_append (Q : DyadicSquare) (p q : CellPath) :
    Q.descendant (p++q) = (Q.descendant p).descendant q := by
  induction p generalizing Q with
  | nil => rfl
  | cons a p ih => exact ih (Q.child a.1 a.2)
theorem DyadicSquare.descendant_subset_take (Q : DyadicSquare) (hQ : 0 < Q.side)
    (p : CellPath) (a : ℕ) : (Q.descendant p).carrier ⊆ (Q.descendant (p.take a)).carrier := by
  have he := Q.descendant_append (p.take a) (p.drop a)
  rw [List.take_append_drop] at he
  rw [he]
  exact (Q.descendant (p.take a)).descendant_subset (Q.descendant_side_pos hQ _) _
theorem leafUnion_inter_prefix (Q : DyadicSquare) (hQ : 0 < Q.side)
    {N a : ℕ} (ha : a ≤ N) {C : Finset CellPath} (hC : C ⊆ dyadicPaths N)
    {P : CellPath} (hP : P.length = a) :
    (Q.descendant P).carrier ∩ leafUnion Q C = leafUnion Q (prefixFiber C a P) := by
  classical
  ext z
  constructor
  · rintro ⟨hzP,hzC⟩
    obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.mp hzC
    have hqN := (mem_dyadicPaths _ _).mp (hC hq)
    have hlen : (q.take a).length = P.length := by simp [List.length_take,hqN,ha,hP]
    have he : q.take a = P := by
      by_contra hne
      exact Set.disjoint_left.mp (Q.descendants_disjoint hQ hlen hne)
        (Q.descendant_subset_take hQ q a hzq) hzP
    exact mem_iUnion₂.mpr ⟨q,by simp [prefixFiber,hq,he],hzq⟩
  · intro hz
    obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.mp hz
    obtain ⟨hq,he⟩ := Finset.mem_filter.mp hq
    refine ⟨?_,mem_iUnion₂.mpr ⟨q,hq,hzq⟩⟩
    rw [← he]
    exact Q.descendant_subset_take hQ q a hzq
theorem restriction_prefix_mass (Q : DyadicSquare) (hQ : 0 < Q.side) (μ : Measure Plane)
    {N a : ℕ} (ha : a ≤ N) {C : Finset CellPath} (hC : C ⊆ dyadicPaths N)
    {P : CellPath} (hP : P.length = a) :
    (μ.restrict (leafUnion Q C)) (Q.descendant P).carrier =
      ∑ q ∈ prefixFiber C a P, μ (Q.descendant q).carrier := by
  rw [Measure.restrict_apply (Q.descendant P).measurable,
    leafUnion_inter_prefix Q hQ ha hC hP]
  exact measure_leafUnion Q hQ μ (fun q hq => hC (Finset.mem_filter.mp hq).1)
theorem restriction_prefix_mass_real (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsFiniteMeasure μ]
    {N a : ℕ} (ha : a ≤ N) {C : Finset CellPath} (hC : C ⊆ dyadicPaths N)
    {P : CellPath} (hP : P.length = a) :
    ((μ.restrict (leafUnion Q C)) (Q.descendant P).carrier).toReal =
      ∑ q ∈ prefixFiber C a P, (μ (Q.descendant q).carrier).toReal := by
  rw [restriction_prefix_mass Q hQ μ ha hC hP, ENNReal.toReal_sum]
  intro q _
  exact measure_ne_top _ _
theorem restriction_prefix_mass_bounds (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsFiniteMeasure μ]
    {N a : ℕ} (ha : a ≤ N) {C : Finset CellPath} (hC : C ⊆ dyadicPaths N)
    {P : CellPath} (hP : P.length = a) {s : ℝ}
    (hm : ∀ q ∈ C, s ≤ (μ (Q.descendant q).carrier).toReal ∧
      (μ (Q.descendant q).carrier).toReal ≤ 2*s) :
    (prefixFiber C a P).card * s ≤
      ((μ.restrict (leafUnion Q C)) (Q.descendant P).carrier).toReal ∧
    ((μ.restrict (leafUnion Q C)) (Q.descendant P).carrier).toReal ≤
      (prefixFiber C a P).card * (2*s) := by
  rw [restriction_prefix_mass_real Q hQ μ ha hC hP]
  constructor
  · calc
      _ = ∑ _q ∈ prefixFiber C a P, s := by simp
      _ ≤ _ := Finset.sum_le_sum fun q hq => (hm q (Finset.mem_filter.mp hq).1).1
  · calc
      _ ≤ ∑ _q ∈ prefixFiber C a P, 2*s :=
        Finset.sum_le_sum fun q hq => (hm q (Finset.mem_filter.mp hq).1).2
      _ = _ := by simp
theorem restriction_total_mass_real (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsFiniteMeasure μ]
    {N : ℕ} {C : Finset CellPath} (hC : C ⊆ dyadicPaths N) :
    (μ (leafUnion Q C)).toReal = ∑ q ∈ C, (μ (Q.descendant q).carrier).toReal := by
  rw [measure_leafUnion Q hQ μ hC, ENNReal.toReal_sum]
  intro q _; exact measure_ne_top _ _
theorem restriction_total_mass_bounds (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsFiniteMeasure μ]
    {N : ℕ} {C : Finset CellPath} (hC : C ⊆ dyadicPaths N) {s : ℝ}
    (hm : ∀ q ∈ C, s ≤ (μ (Q.descendant q).carrier).toReal ∧
      (μ (Q.descendant q).carrier).toReal ≤ 2*s) :
    C.card*s ≤ (μ (leafUnion Q C)).toReal ∧
      (μ (leafUnion Q C)).toReal ≤ C.card*(2*s) := by
  rw [restriction_total_mass_real Q hQ μ hC]
  constructor
  · calc
      _ = ∑ _q ∈ C, s := by simp
      _ ≤ _ := Finset.sum_le_sum fun q hq => (hm q hq).1
  · calc
      _ ≤ ∑ _q ∈ C, 2*s := Finset.sum_le_sum fun q hq => (hm q hq).2
      _ = _ := by simp
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped ENNReal
theorem regularization_class_leaf_bounds (Q : DyadicSquare) (μ : Measure Plane)
    [IsProbabilityMeasure μ] (N B : ℕ) {p : CellPath}
    (_hp : p ∈ regularizationLeaves Q μ N) :
    let L := regularizationLeaves Q μ N
    let F := regularizationLabel Q μ N B
    let s := leafBinEndpoint N (leafMassBin N (μ (Q.descendant p).carrier).toReal)
    0 < s ∧ ∀ q ∈ classLeaves L F (F p),
      s ≤ (μ (Q.descendant q).carrier).toReal ∧ (μ (Q.descendant q).carrier).toReal ≤ 2*s := by
  refine ⟨leafBinEndpoint_pos _ _,?_⟩
  intro q hq
  obtain ⟨hq,hF⟩ := Finset.mem_filter.mp hq
  have hb := retained_leaf_mass_bin_bounds Q μ N hq
  have he := regularization_label_mass_bin Q μ N B hF
  dsimp only at hb ⊢
  rw [he] at hb
  exact ⟨hb.1,hb.2.le⟩
theorem ratio_bounds_of_mass_bounds {x t s u v C : ℝ}
    (hs : 0 < s) (hu : 0 < u) (hv : 0 < v) (hC : 0 < C)
    (hx : u*s ≤ x ∧ x ≤ C*u*s) (ht : v*s ≤ t ∧ t ≤ C*v*s) :
    (u/v)/C ≤ x/t ∧ x/t ≤ C*(u/v) := by
  have htpos : 0 < t := (mul_pos hv hs).trans_le ht.1
  have hxn : 0 ≤ x := (mul_pos hu hs).le.trans hx.1
  constructor
  · have hh : (u*s)/(C*v*s) ≤ x/t := div_le_div₀ hxn hx.1 htpos ht.2
    rw [mul_div_mul_right _ _ hs.ne'] at hh
    simpa only [div_div, mul_comm C v] using hh
  · have hh : x/t ≤ (C*u*s)/(v*s) := div_le_div₀ (by positivity) hx.2 (mul_pos hv hs) ht.1
    simpa only [mul_div_mul_right _ _ hs.ne', mul_div_assoc] using hh
theorem regularization_grid_mass_bounds (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsProbabilityMeasure μ] (N : ℕ) {B : ℕ} (hB : 0 < B)
    {p : CellPath} (hp : p ∈ regularizationLeaves Q μ N)
    {i : ℕ} (hi : i ≤ N/B+1) {P : CellPath}
    (hP : P ∈ (classLeaves (regularizationLeaves Q μ N) (regularizationLabel Q μ N B)
      (regularizationLabel Q μ N B p)).image (List.take (blockDepth N B i))) :
    let L := regularizationLeaves Q μ N
    let F := regularizationLabel Q μ N B
    let K := N/B+1
    let M := (blockProduct L F N B i p : ℝ) / (blockProduct L F N B K p : ℝ)
    let ρ := normalizedClass Q μ L F (F p)
    M/(2:ℝ)^(K+1) ≤ (ρ (Q.descendant P).carrier).toReal ∧
      (ρ (Q.descendant P).carrier).toReal ≤ (2:ℝ)^(K+1)*M := by
  classical
  let L := regularizationLeaves Q μ N
  let F := regularizationLabel Q μ N B
  let K := N/B+1
  let C := classLeaves L F (F p)
  let s := leafBinEndpoint N (leafMassBin N (μ (Q.descendant p).carrier).toReal)
  have hL : L ⊆ dyadicPaths N := Finset.filter_subset _ _
  have hC : C ⊆ dyadicPaths N := fun q hq => hL (Finset.mem_filter.mp hq).1
  have hleaf := regularization_class_leaf_bounds Q μ N B hp
  have hs : 0 < s := hleaf.1
  have hm : ∀ q ∈ C, s ≤ (μ (Q.descendant q).carrier).toReal ∧
      (μ (Q.descendant q).carrier).toReal ≤ 2*s := hleaf.2
  have hlen : P.length = blockDepth N B i := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hP
    have hqN := (mem_dyadicPaths _ _).mp (hC hq)
    simp [List.length_take,hqN]
  have hc := blockClass_leaf_count hL B (sourceLeafLabel Q μ N) K p hi hP
  have hr := blockClass_root_count hL hB (sourceLeafLabel Q μ N) hp
  change blockProduct L F N B i p ≤ (prefixFiber C (blockDepth N B i) P).card ∧
    (prefixFiber C (blockDepth N B i) P).card ≤ 2^i*blockProduct L F N B i p at hc
  change blockProduct L F N B K p ≤ C.card ∧ C.card ≤ 2^K*blockProduct L F N B K p at hr
  have hmass := restriction_prefix_mass_bounds Q hQ μ (Nat.sub_le _ _) hC hlen hm
  have htotal := restriction_total_mass_bounds Q hQ μ hC hm
  have hpow : (2:ℝ)^i ≤ (2:ℝ)^K := by exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hi
  have hu : 0 < (blockProduct L F N B i p : ℝ) := by exact_mod_cast blockProduct_pos L F N B i p
  have hv : 0 < (blockProduct L F N B K p : ℝ) := by exact_mod_cast blockProduct_pos L F N B K p
  have hci : (blockProduct L F N B i p : ℝ) ≤ (prefixFiber C (blockDepth N B i) P).card ∧
    (prefixFiber C (blockDepth N B i) P).card ≤ (2:ℝ)^i*(blockProduct L F N B i p : ℝ) := by
    exact_mod_cast hc
  have hcr : (blockProduct L F N B K p : ℝ) ≤ C.card ∧
    (C.card : ℝ) ≤ (2:ℝ)^K*(blockProduct L F N B K p : ℝ) := by exact_mod_cast hr
  have hx : (blockProduct L F N B i p : ℝ)*s ≤
      ((μ.restrict (leafUnion Q C)) (Q.descendant P).carrier).toReal ∧
      ((μ.restrict (leafUnion Q C)) (Q.descendant P).carrier).toReal ≤
        (2:ℝ)^(K+1)*(blockProduct L F N B i p : ℝ)*s := by
    constructor
    · exact (mul_le_mul_of_nonneg_right hci.1 hs.le).trans hmass.1
    · have hc' := hci.2.trans (mul_le_mul_of_nonneg_right hpow hu.le)
      have hh := hmass.2.trans (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ 2*s))
      simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hh
  have ht : (blockProduct L F N B K p : ℝ)*s ≤ (μ (leafUnion Q C)).toReal ∧
      (μ (leafUnion Q C)).toReal ≤ (2:ℝ)^(K+1)*(blockProduct L F N B K p : ℝ)*s := by
    constructor
    · exact (mul_le_mul_of_nonneg_right hcr.1 hs.le).trans htotal.1
    · have hh := htotal.2.trans (mul_le_mul_of_nonneg_right hcr.2 (by positivity : 0 ≤ 2*s))
      simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hh
  have hh := ratio_bounds_of_mass_bounds hs hu hv (by positivity) hx ht
  dsimp only
  simpa only [normalizedClass, classMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv,
    mul_comm] using hh
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped ENNReal
theorem normalizedClass_real (Q : DyadicSquare) (μ : Measure Plane)
    (L : Finset CellPath) (F : CellPath → List ℕ) (T : List ℕ) (S : Set Plane) :
    (normalizedClass Q μ L F T S).toReal =
      ((μ.restrict (leafUnion Q (classLeaves L F T))) S).toReal /
        (μ (leafUnion Q (classLeaves L F T))).toReal := by
  simp only [normalizedClass,classMeasure,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply_univ,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv,mul_comm]
theorem normalizedClass_occupied_prefix (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) {N n : ℕ} (hn : n ≤ N) {L : Finset CellPath}
    (hL : L ⊆ dyadicPaths N) (F : CellPath → List ℕ) (T : List ℕ)
    {P : CellPath} (hP : P.length = n)
    (hp : 0 < (normalizedClass Q μ L F T (Q.descendant P).carrier).toReal) :
    P ∈ (classLeaves L F T).image (List.take n) := by
  classical
  have hC : classLeaves L F T ⊆ dyadicPaths N := fun q hq => hL (Finset.mem_filter.mp hq).1
  have hne : (prefixFiber (classLeaves L F T) n P).Nonempty := by
    by_contra he
    have hz : prefixFiber (classLeaves L F T) n P = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    rw [normalizedClass_real,restriction_prefix_mass Q hQ μ hn hC hP,hz] at hp
    simp at hp
  obtain ⟨q,hq⟩ := hne
  obtain ⟨hq,he⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_image.mpr ⟨q,hq,he⟩
theorem regularization_class_positive (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsProbabilityMeasure μ] (N B : ℕ) {p : CellPath}
    (hp : p ∈ regularizationLeaves Q μ N) :
    0 < (classMeasure Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N B)
      (regularizationLabel Q μ N B p) univ).toReal := by
  classical
  let L := regularizationLeaves Q μ N
  let F := regularizationLabel Q μ N B
  let C := classLeaves L F (F p)
  have hm := regularization_class_leaf_bounds Q μ N B hp
  have hpC : p ∈ C := Finset.mem_filter.mpr ⟨hp, rfl⟩
  have hC : C ⊆ dyadicPaths N := fun q hq =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hcount : 0 < (C.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨p,hpC⟩
  have hh := restriction_total_mass_bounds Q hQ μ hC hm.2
  simpa only [classMeasure, Measure.restrict_apply_univ] using (mul_pos hcount hm.1).trans_le hh.1
theorem regularization_class_probability (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsProbabilityMeasure μ] (N B : ℕ) {p : CellPath}
    (hp : p ∈ regularizationLeaves Q μ N) :
    IsProbabilityMeasure (normalizedClass Q μ (regularizationLeaves Q μ N)
      (regularizationLabel Q μ N B) (regularizationLabel Q μ N B p)) := by
  apply normalizedClass_probability
  intro he
  have hh := regularization_class_positive Q hQ μ N B hp
  rw [he,ENNReal.toReal_zero] at hh
  exact (lt_irrefl 0) hh
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ENNReal
theorem sourceClass_grid_comparison (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {p : CellPath} (hp : p ∈ regularizationLeaves Q μ N)
    {i : ℕ} (hi : i ≤ N/B+1) {P : CellPath}
    (hP : P ∈ (classLeaves (regularizationLeaves Q μ N) (regularizationLabel Q μ N B)
      (regularizationLabel Q μ N B p)).image (List.take (blockDepth N B i))) :
    (((2:ℝ)^N)^(-sourceProfile Q μ N B p (blockDepth N B i)))/(2:ℝ)^(N/B+2) ≤
      (sourceClass Q μ N B p (Q.descendant P).carrier).toReal ∧
    (sourceClass Q μ N B p (Q.descendant P).carrier).toReal ≤
      (2:ℝ)^(N/B+2)*(((2:ℝ)^N)^(-sourceProfile Q μ N B p (blockDepth N B i))) := by
  classical
  rw [sourceProfile,regularizedProfile_reference_grid hN (show regularizationLeaves Q μ N ⊆ dyadicPaths N from Finset.filter_subset _ _)
    (regularizationLabel Q μ N B) hB p hi]
  exact regularization_grid_mass_bounds Q hQ μ N hB hp hi hP
theorem profile_bracket_mass_bound {R C lam m₀ mₙ m₁ x₀ xₙ x₁ : ℝ}
    (hR : 1 ≤ R) (hC : 0 < C) (hCL : C ≤ R^lam)
    (hml : m₁-mₙ ≤ 2*lam) (hmu : mₙ-m₀ ≤ 2*lam)
    (hlo : R^(-m₁)/C ≤ x₁) (hhi : x₀ ≤ C*R^(-m₀))
    (hxl : x₁ ≤ xₙ) (hxu : xₙ ≤ x₀) :
    R^(-3*lam)*R^(-mₙ) ≤ xₙ ∧ xₙ ≤ R^(3*lam)*R^(-mₙ) := by
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  constructor
  · apply le_trans ?_ (hlo.trans hxl)
    apply (le_div_iff₀ hC).mpr
    calc
      R^(-3*lam)*R^(-mₙ)*C ≤ R^(-3*lam)*R^(-mₙ)*R^lam :=
        mul_le_mul_of_nonneg_left hCL (by positivity)
      _ = R^(-2*lam-mₙ) := by rw [← Real.rpow_add hRp,← Real.rpow_add hRp]; congr 1; ring
      _ ≤ R^(-m₁) := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  · apply le_trans (hxu.trans hhi)
    calc
      C*R^(-m₀) ≤ R^lam*R^(-m₀) := mul_le_mul_of_nonneg_right hCL (by positivity)
      _ = R^(lam-m₀) := by rw [← Real.rpow_add hRp]; rfl
      _ ≤ R^(3*lam-mₙ) := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
      _ = R^(3*lam)*R^(-mₙ) := Real.rpow_add hRp _ _
theorem sourceProfile_short_increment (Q : DyadicSquare) (μ : Measure Plane)
    {N B : ℕ} (hN : 0 < N) (hB : 0 < B) (p : CellPath) {lam u v : ℝ}
    (hwidth : (B:ℝ) ≤ lam*(N:ℝ)) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ N)
    (hshort : v-u ≤ B) :
    sourceProfile Q μ N B p v-sourceProfile Q μ N B p u ≤ 2*lam := by
  classical
  have hh := regularizedProfile_increment hN (show regularizationLeaves Q μ N ⊆ dyadicPaths N from Finset.filter_subset _ _)
    (regularizationLabel Q μ N B) hB p hu huv hv
  apply hh.2.trans
  apply (div_le_iff₀ (by exact_mod_cast hN : 0 < (N:ℝ))).mpr
  nlinarith
theorem sourceClass_all_depth_comparison (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {lam : ℝ} (hwidth : (B:ℝ) ≤ lam*(N:ℝ))
    (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p : CellPath} (hp : p ∈ regularizationLeaves Q μ N)
    {n : ℕ} (hn : n ≤ N) {P : CellPath}
    (hP : P ∈ (classLeaves (regularizationLeaves Q μ N) (regularizationLabel Q μ N B)
      (regularizationLabel Q μ N B p)).image (List.take n)) :
    ((2:ℝ)^N)^(-3*lam)*((2:ℝ)^N)^(-sourceProfile Q μ N B p n) ≤
      (sourceClass Q μ N B p (Q.descendant P).carrier).toReal ∧
    (sourceClass Q μ N B p (Q.descendant P).carrier).toReal ≤
      ((2:ℝ)^N)^(3*lam)*((2:ℝ)^N)^(-sourceProfile Q μ N B p n) := by
  classical
  let i := (N-n)/B
  have hb := blockDepth_brackets hn hB
  change i < N/B+1 ∧ blockDepth N B (i+1) ≤ n ∧ n ≤ blockDepth N B i ∧
    blockDepth N B i-n ≤ B ∧ n-blockDepth N B (i+1) ≤ B at hb
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hP
  let ρ := sourceClass Q μ N B p
  have : IsProbabilityMeasure ρ := regularization_class_probability Q hQ μ N B hp
  have hgp := sourceClass_grid_comparison Q hQ μ hN hB hp (Nat.le_of_lt hb.1)
    (Finset.mem_image.mpr ⟨q,hq,rfl⟩)
  have hgm := sourceClass_grid_comparison Q hQ μ hN hB hp (by omega : i+1 ≤ N/B+1)
    (Finset.mem_image.mpr ⟨q,hq,rfl⟩)
  have hmono₁ : ρ (Q.descendant (q.take (blockDepth N B i))).carrier ≤
      ρ (Q.descendant (q.take n)).carrier := by
    apply measure_mono
    have hh := Q.descendant_subset_take hQ (q.take (blockDepth N B i)) n
    simpa only [List.take_take,Nat.min_eq_left hb.2.2.1] using hh
  have hmono₀ : ρ (Q.descendant (q.take n)).carrier ≤
      ρ (Q.descendant (q.take (blockDepth N B (i+1)))).carrier := by
    apply measure_mono
    have hh := Q.descendant_subset_take hQ (q.take n) (blockDepth N B (i+1))
    simpa only [List.take_take,Nat.min_eq_left hb.2.1] using hh
  have hml := sourceProfile_short_increment Q μ hN hB p hwidth
    (Nat.cast_nonneg n) (Nat.cast_le.mpr hb.2.2.1)
    (Nat.cast_le.mpr (Nat.sub_le N (i*B))) (by
      simpa only [Nat.cast_sub hb.2.2.1] using
        (show (((blockDepth N B i-n):ℕ):ℝ) ≤ (B:ℝ) by exact_mod_cast hb.2.2.2.1))
  have hmu := sourceProfile_short_increment Q μ hN hB p hwidth
    (Nat.cast_nonneg (blockDepth N B (i+1))) (Nat.cast_le.mpr hb.2.1) (Nat.cast_le.mpr hn) (by
      simpa only [Nat.cast_sub hb.2.1] using
        (show (((n-blockDepth N B (i+1)):ℕ):ℝ) ≤ (B:ℝ) by exact_mod_cast hb.2.2.2.2))
  exact profile_bracket_mass_bound (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    (by positivity) hlarge hml hmu hgp.1 hgm.2
    (ENNReal.toReal_mono (measure_ne_top ρ _) hmono₁)
    (ENNReal.toReal_mono (measure_ne_top ρ _) hmono₀)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped ENNReal
theorem sourceClass_occupied_comparison (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {lam : ℝ} (hwidth : (B:ℝ) ≤ lam*(N:ℝ))
    (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p : CellPath} (hp : p ∈ regularizationLeaves Q μ N)
    {n : ℕ} (hn : n ≤ N) {P : CellPath} (hP : P.length = n)
    (hpos : 0 < sourceClass Q μ N B p (Q.descendant P).carrier) :
    ((2:ℝ)^N)^(-3*lam)*((2:ℝ)^N)^(-sourceProfile Q μ N B p n) ≤
      (sourceClass Q μ N B p (Q.descendant P).carrier).toReal ∧
    (sourceClass Q μ N B p (Q.descendant P).carrier).toReal ≤
      ((2:ℝ)^N)^(3*lam)*((2:ℝ)^N)^(-sourceProfile Q μ N B p n) := by
  classical
  have : IsProbabilityMeasure (sourceClass Q μ N B p) := regularization_class_probability Q hQ μ N B hp
  apply sourceClass_all_depth_comparison Q hQ μ hN hB hwidth hlarge hp hn
  apply normalizedClass_occupied_prefix Q hQ μ hn
    (show regularizationLeaves Q μ N ⊆ dyadicPaths N from Finset.filter_subset _ _)
    (regularizationLabel Q μ N B) (regularizationLabel Q μ N B p) hP
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top (sourceClass Q μ N B p) _)
theorem sourceProfile_upper (Q : DyadicSquare) (μ : Measure Plane) {N B : ℕ}
    (hN : 0 < N) (hB : 0 < B) (p : CellPath) {u : ℝ} (hu : 0 ≤ u) (huN : u ≤ N) :
    sourceProfile Q μ N B p u-u/(N:ℝ) ≤ u/(N:ℝ) := by
  classical
  have hh := regularizedProfile_increment hN
    (show regularizationLeaves Q μ N ⊆ dyadicPaths N from Finset.filter_subset _ _)
    (regularizationLabel Q μ N B) hB p (le_refl 0) hu huN
  have hupper := hh.2
  rw [regularizedProfile_zero, sub_zero, sub_zero, mul_div_assoc] at hupper
  change regularizedProfile _ _ _ _ _ _ u-u/(N:ℝ) ≤ u/(N:ℝ)
  linarith
theorem normalizedClass_real_le (Q : DyadicSquare) (μ : Measure Plane) [IsFiniteMeasure μ]
    (L : Finset CellPath) (F : CellPath → List ℕ) (T : List ℕ) {t : ℝ} (ht : 0 < t)
    (hmass : t ≤ (classMeasure Q μ L F T univ).toReal) (S : Set Plane) :
    (normalizedClass Q μ L F T S).toReal ≤ (μ S).toReal/t := by
  rw [normalizedClass_real]
  have hr : ((μ.restrict (leafUnion Q (classLeaves L F T))) S).toReal ≤ (μ S).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_apply_le _ _)
  have hm : t ≤ (μ (leafUnion Q (classLeaves L F T))).toReal := by
    simpa only [classMeasure,Measure.restrict_apply_univ] using hmass
  exact div_le_div₀ ENNReal.toReal_nonneg hr ht hm
theorem sourceProfile_frostman_lower (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {lam δ : ℝ} (hwidth : (B:ℝ) ≤ lam*(N:ℝ))
    (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p : CellPath} (hp : p ∈ regularizationLeaves Q μ N)
    (hmass : ((2:ℝ)^N)^(-lam) ≤
      (classMeasure Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N B)
        (regularizationLabel Q μ N B p) Set.univ).toReal)
    (hcell : ∀ n ≤ N, ∀ P : CellPath, P.length = n →
      (μ (Q.descendant P).carrier).toReal ≤
        ((2:ℝ)^N)^lam * ((2:ℝ)^N)^(-(1+δ)*(n:ℝ)/(N:ℝ)))
    {n : ℕ} (hn : n ≤ N) :
    δ*(n:ℝ)/(N:ℝ)-5*lam ≤ sourceProfile Q μ N B p n-(n:ℝ)/(N:ℝ) := by
  classical
  let R : ℝ := (2:ℝ)^N
  have hR : 1 < R := one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hN.ne'
  have hRp : 0 < R := (zero_lt_one.trans hR)
  have hpN : p.length = N := (mem_dyadicPaths _ _).mp (Finset.mem_filter.mp hp).1
  have hPn : (p.take n).length = n := by simp [List.length_take,hpN,hn]
  have hpC : p ∈ classLeaves (regularizationLeaves Q μ N) (regularizationLabel Q μ N B)
      (regularizationLabel Q μ N B p) := Finset.mem_filter.mpr ⟨hp, rfl⟩
  have hcomp := sourceClass_all_depth_comparison Q hQ μ hN hB hwidth hlarge hp hn
    (Finset.mem_image.mpr ⟨p,hpC,rfl⟩)
  have hnorm := normalizedClass_real_le Q μ (regularizationLeaves Q μ N)
    (regularizationLabel Q μ N B) (regularizationLabel Q μ N B p)
    (Real.rpow_pos_of_pos hRp (-lam)) hmass (Q.descendant (p.take n)).carrier
  have hu := hnorm.trans (div_le_div_of_nonneg_right (hcell n hn (p.take n) hPn) (by positivity))
  have hpow : R^(-3*lam-sourceProfile Q μ N B p n) ≤ R^(2*lam-(1+δ)*(n:ℝ)/(N:ℝ)) := by
    have hh := hcomp.1.trans hu
    change R^(-3*lam)*R^(-sourceProfile Q μ N B p n) ≤
      (R^lam*R^(-(1+δ)*(n:ℝ)/(N:ℝ)))/R^(-lam) at hh
    rw [← Real.rpow_add hRp,← Real.rpow_add hRp,← Real.rpow_sub hRp] at hh
    convert hh using 1
    congr 1
    ring
  have he := (Real.rpow_le_rpow_left_iff hR).mp hpow
  have heq : (1+δ)*(n:ℝ)/(N:ℝ) = (n:ℝ)/(N:ℝ)+δ*(n:ℝ)/(N:ℝ) := by ring
  rw [heq] at he
  linarith
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem DyadicSquare.center_mem (Q : DyadicSquare) (hQ : 0 < Q.side) : Q.center ∈ Q.carrier := by
  simp only [center,carrier,mem_ofPred_eq,Matrix.cons_val_zero,Matrix.cons_val_one]
  constructor
  · linarith
  · exact ⟨by linarith,by linarith,by linarith⟩
theorem box_subset_of_meets_scaled_ball (Q : DyadicSquare) (x : Plane) {r w C₀ : ℝ}
    (hside : Q.side = w) (hr : r ≤ C₀*w)
    (hmeet : (Q.carrier ∩ ball x r).Nonempty) :
    Q.box ⊆ Icc (x 0-(C₀+1)*w) (x 0+(C₀+1)*w) ×ˢ
      Icc (x 1-(C₀+1)*w) (x 1+(C₀+1)*w) := by
  obtain ⟨z,hz,hball⟩ := hmeet
  have hx0 := abs_lt.mp ((plane_coordinate_dist_le z x 0).trans_lt hball)
  have hx1 := abs_lt.mp ((plane_coordinate_dist_le z x 1).trans_lt hball)
  intro u hu
  simp only [DyadicSquare.box,mem_prod,mem_Ico] at hu
  simp only [DyadicSquare.carrier,mem_ofPred_eq] at hz
  simp only [mem_prod,mem_Icc]
  rw [hside] at hz hu
  constructor <;> constructor <;>
    linarith [hu.1.1,hu.1.2,hu.2.1,hu.2.2,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2,
      hx0.1,hx0.2,hx1.1,hx1.2]
theorem dyadic_scaled_ball_card_le (Q : DyadicSquare) (hQ : 0 < Q.side)
    (n : ℕ) (x : Plane) {r C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hr : r ≤ C₀*(Q.side/(2:ℝ)^n)) :
    ((cellsMeeting Q n x r).card:ℝ) ≤ 4*(C₀+1)^2 := by
  classical
  let S := cellsMeeting Q n x r
  let w := Q.side/(2:ℝ)^n
  have hw : 0 < w := by dsimp [w]; positivity
  have hlen {path : List (Bool × Bool)} (hp : path ∈ S) : path.length = n :=
    (mem_dyadicPaths n path).mp (Finset.mem_filter.mp hp).1
  have hside {path : List (Bool × Bool)} (hp : path ∈ S) :
      (Q.descendant path).side = w := by rw [Q.descendant_side,hlen hp]
  have hdis : PairwiseDisjoint (S : Set (List (Bool × Bool)))
      (fun p => (Q.descendant p).box) := by
    intro p hp q hq hne
    exact Q.boxes_disjoint hQ ((hlen hp).trans (hlen hq).symm) hne
  have harea : (∑ _path ∈ S, ENNReal.ofReal w*ENNReal.ofReal w) ≤
      ENNReal.ofReal (2*(C₀+1)*w)*ENNReal.ofReal (2*(C₀+1)*w) := by
    calc
      _ = ∑ p ∈ S, (volume.prod volume) (Q.descendant p).box := by
        apply Finset.sum_congr rfl
        intro p hp; rw [DyadicSquare.box_area,hside hp]
      _ = (volume.prod volume) (⋃ p ∈ S, (Q.descendant p).box) :=
        (measure_biUnion_finset hdis (fun p _ => (Q.descendant p).box_measurable)).symm
      _ ≤ (volume.prod volume)
          (Icc (x 0-(C₀+1)*w) (x 0+(C₀+1)*w) ×ˢ Icc (x 1-(C₀+1)*w) (x 1+(C₀+1)*w)) := by
        apply measure_mono
        intro u hu
        obtain ⟨p,hp,hu⟩ := mem_iUnion₂.mp hu
        exact box_subset_of_meets_scaled_ball _ x (hside hp) hr (Finset.mem_filter.mp hp).2 hu
      _ = _ := by
        rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
        congr 2 <;> ring
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) harea
  simp only [Finset.sum_const,nsmul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hw.le, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*(C₀+1)*w)] at hreal
  have he : (2*(C₀+1)*w)*(2*(C₀+1)*w) = (4*(C₀+1)^2)*(w*w) := by ring
  rw [he,mul_assoc] at hreal
  apply (mul_le_mul_iff_left₀ (mul_pos hw hw)).mp
  simpa only [mul_assoc] using hreal
theorem dyadic_cell_frostman_bound (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) {s C : ℝ} (hball : ∀ x : Plane, ∀ r > 0,
      μ (ball x r) ≤ ENNReal.ofReal (C*r^s)) (p : List (Bool × Bool)) :
    μ (Q.descendant p).carrier ≤ ENNReal.ofReal (C*(3*(Q.descendant p).side)^s) := by
  let P := Q.descendant p
  have hP : 0 < P.side := Q.descendant_side_pos hQ p
  apply le_trans (measure_mono ?_) (hball P.center (3*P.side) (by positivity))
  intro z hz
  apply lt_of_le_of_lt (P.dist_le hP.le hz (P.center_mem hP))
  linarith
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem occupied_center_count_le (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ν : Measure Plane) [IsFiniteMeasure ν] {g p : ℕ} (hgp : g ≤ p)
    (x : Plane) {r C₀ lo hi : ℝ} (hC₀ : 0 ≤ C₀) (hr : r ≤ C₀*(Q.side/(2:ℝ)^g))
    (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hfine : ∀ q ∈ dyadicPaths p, 0 < ν (Q.descendant q).carrier →
      lo ≤ (ν (Q.descendant q).carrier).toReal)
    (hcoarse : ∀ q ∈ dyadicPaths g, 0 < ν (Q.descendant q).carrier →
      (ν (Q.descendant q).carrier).toReal ≤ hi) :
    ((occupiedCenterCells Q ν p x r).card:ℝ) ≤ (4*(C₀+1)^2)*hi/lo := by
  classical
  let S := occupiedCenterCells Q ν p x r
  let T := S.image (List.take g)
  have hS : S ⊆ dyadicPaths p := Finset.filter_subset _ _
  have hT : T ⊆ dyadicPaths g := by
    intro c hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    have hl := (mem_dyadicPaths _ _).mp (hS hq)
    simp [mem_dyadicPaths,List.length_take,hl,hgp]
  have hpos {q : CellPath} (hq : q ∈ S) : 0 < ν (Q.descendant q).carrier :=
    (Finset.mem_filter.mp hq).2.1
  have hparent (q : CellPath) : (Q.descendant q).carrier ⊆ (Q.descendant (q.take g)).carrier :=
    Q.descendant_subset_take hQ q g
  have hTm : T ⊆ cellsMeeting Q g x r := by
    intro c hc
    have hc' := hT hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    refine Finset.mem_filter.mpr ⟨hc',?_⟩
    refine ⟨(Q.descendant q).center,?_,(Finset.mem_filter.mp hq).2.2⟩
    exact hparent q ((Q.descendant q).center_mem (Q.descendant_side_pos hQ q))
  have hcard : (T.card:ℝ) ≤ 4*(C₀+1)^2 := by
    have hh : (T.card:ℝ) ≤ ((cellsMeeting Q g x r).card:ℝ) := by exact_mod_cast Finset.card_le_card hTm
    exact hh.trans (dyadic_scaled_ball_card_le Q hQ g x hC₀ hr)
  have hcover : leafUnion Q S ⊆ leafUnion Q T := by
    intro z hz
    obtain ⟨q,hq,hz⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨q.take g,Finset.mem_image.mpr ⟨q,hq,rfl⟩,hparent q hz⟩
  have hsum : (S.card:ℝ)*lo ≤ (T.card:ℝ)*hi := by
    calc
      _ = ∑ _q ∈ S, lo := by simp
      _ ≤ ∑ q ∈ S, (ν (Q.descendant q).carrier).toReal :=
        Finset.sum_le_sum (fun q hq => hfine q (hS hq) (hpos hq))
      _ = (ν (leafUnion Q S)).toReal := (restriction_total_mass_real Q hQ ν hS).symm
      _ ≤ (ν (leafUnion Q T)).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hcover)
      _ = ∑ q ∈ T, (ν (Q.descendant q).carrier).toReal := restriction_total_mass_real Q hQ ν hT
      _ ≤ ∑ _q ∈ T, hi := by
        apply Finset.sum_le_sum
        intro c hc
        apply hcoarse c (hT hc)
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
        exact (hpos hq).trans_le (measure_mono (hparent q))
      _ = _ := by simp
  exact (le_div_iff₀ hlo).mpr (hsum.trans (mul_le_mul_of_nonneg_right hcard hhi))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ENNReal
theorem sourceClass_local_count (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {lam : ℝ} (hwidth : (B:ℝ) ≤ lam*(N:ℝ))
    (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p₀ : CellPath} (hp₀ : p₀ ∈ regularizationLeaves Q μ N)
    {g p : ℕ} (hgp : g ≤ p) (hpN : p ≤ N) (x : Plane) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ((occupiedCenterCells Q (sourceClass Q μ N B p₀) p x (C₀/(2:ℝ)^g)).card:ℝ) ≤
      (4*(C₀/Q.side+1)^2)*((2:ℝ)^N)^
        (sourceProfile Q μ N B p₀ p-sourceProfile Q μ N B p₀ g+6*lam) := by
  have : IsProbabilityMeasure (sourceClass Q μ N B p₀) := regularization_class_probability Q hQ μ N B hp₀
  let R : ℝ := (2:ℝ)^N
  have hRp : 0 < R := by dsimp [R]; positivity
  have hh := occupied_center_count_le Q hQ (sourceClass Q μ N B p₀) hgp x
    (C₀ := C₀/Q.side) (by positivity) (r := C₀/(2:ℝ)^g)
    (div_mul_div_cancel₀ (ne_of_gt hQ)).ge
    (lo := R^(-3*lam)*R^(-sourceProfile Q μ N B p₀ p)) (by positivity)
    (hi := R^(3*lam)*R^(-sourceProfile Q μ N B p₀ g)) (by positivity)
    (fun q hq hpos => (sourceClass_occupied_comparison Q hQ μ hN hB hwidth hlarge hp₀ hpN
      ((mem_dyadicPaths p q).mp hq) hpos).1)
    (fun q hq hpos => (sourceClass_occupied_comparison Q hQ μ hN hB hwidth hlarge hp₀ (hgp.trans hpN)
      ((mem_dyadicPaths g q).mp hq) hpos).2)
  apply hh.trans_eq
  rw [mul_div_assoc]
  congr 1
  rw [← Real.rpow_add hRp,← Real.rpow_add hRp,← Real.rpow_sub hRp]
  congr 1
  ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
theorem planeDot_abs_le (v w : Plane) : |planeDot v w| ≤ ‖v‖*‖w‖ := by
  have hv := EuclideanSpace.real_norm_sq_eq v
  have hw := EuclideanSpace.real_norm_sq_eq w
  simp only [Fin.sum_univ_two] at hv hw
  have hsq : (planeDot v w)^2 ≤ ‖v‖^2*‖w‖^2 := by
    rw [hv,hw]
    unfold planeDot
    nlinarith [sq_nonneg (v 0*w 1-v 1*w 0)]
  have hp : 0 ≤ ‖v‖*‖w‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [sq_abs (planeDot v w),abs_nonneg (planeDot v w)]
theorem graph_transverse_identity (z s : ℝ) (ξ v w : Plane) :
    (1+z^2)*planeDot ξ (graphDerivative s v w) =
      planeDot (quarterTurn ξ-z • ξ) v +
        planeDot ξ (quarterTurn (graphA z v+s • graphB z w) +
          z • (graphA z v+s • graphB z w)) := by
  simp [planeDot,quarterTurn,graphDerivative,graphA,graphB]
  ring
theorem graph_direction_transverse (z : ℝ) (ξ v : Plane) :
    planeDot (quarterTurn (graphDirection z ξ)) v =
      (Real.sqrt (1+z^2))⁻¹ * planeDot (quarterTurn ξ-z • ξ) v := by
  simp [planeDot,quarterTurn,graphDirection]
  ring
theorem graph_product_strip (z s S : ℝ) (ξ v w : Plane)
    (hξ : ‖ξ‖ = 1) (hS : 0 ≤ S)
    (hchart : Real.sqrt (1+z^2) ≤ 4)
    (hedge : ‖graphA z v+s • graphB z w‖ ≤ S)
    (hderiv : |planeDot ξ (graphDerivative s v w)| ≤ S) :
    |planeDot (quarterTurn (graphDirection z ξ)) v| ≤ 5*S := by
  let t := Real.sqrt (1+z^2)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht2 : t^2 = 1+z^2 := Real.sq_sqrt (by positivity)
  let e := graphA z v+s • graphB z w
  have herr : |planeDot ξ (quarterTurn e+z • e)| ≤ t*S := by
    calc
      _ ≤ ‖ξ‖*‖quarterTurn e+z • e‖ := planeDot_abs_le _ _
      _ = t*‖e‖ := by rw [hξ,one_mul,norm_quarterTurn_add]
      _ ≤ t*S := mul_le_mul_of_nonneg_left hedge ht.le
  have hid := graph_transverse_identity z s ξ v w
  have htrans : |planeDot (quarterTurn ξ-z • ξ) v| ≤ (t^2+t)*S := by
    have he : planeDot (quarterTurn ξ-z • ξ) v =
        (1+z^2)*planeDot ξ (graphDerivative s v w) -
          planeDot ξ (quarterTurn e+z • e) := by dsimp [e]; linarith [hid]
    rw [he]
    calc
      _ ≤ |(1+z^2)*planeDot ξ (graphDerivative s v w)| +
          |planeDot ξ (quarterTurn e+z • e)| := abs_sub _ _
      _ ≤ (t^2)*S+t*S := by
        rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1+z^2),← ht2]
        exact add_le_add (mul_le_mul_of_nonneg_left hderiv (sq_nonneg _)) herr
      _ = _ := by ring
  rw [graph_direction_transverse,abs_mul,abs_of_pos (inv_pos.mpr ht)]
  change t⁻¹ * |planeDot (quarterTurn ξ-z • ξ) v| ≤ 5*S
  have hmul := mul_le_mul_of_nonneg_left htrans (inv_nonneg.mpr ht.le)
  have he : t⁻¹*((t^2+t)*S) = (t+1)*S := by field_simp
  rw [he] at hmul
  exact hmul.trans (by dsimp [t] at *; nlinarith)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
theorem measurable_stripCount {ι : Type} (S : Finset ι) (v : ι → Plane) (W : ℝ) :
    Measurable (fun ω : Plane => stripCount S v W ω) := by
  classical
  have he : (fun ω : Plane => stripCount S v W ω) =
      fun ω => ∑ i ∈ S, if |planeDot (v i) ω| ≤ W then (1:ℕ) else 0 := by
    funext ω
    simp [stripCount]
  rw [he]
  apply Finset.measurable_sum
  intro i _
  apply Measurable.ite _ measurable_const measurable_const
  apply measurableSet_le _ measurable_const
  have hc : Continuous (fun ω : Plane => |planeDot (v i) ω|) := by
    unfold planeDot
    fun_prop
  exact hc.measurable
theorem stripCount_neg {ι : Type} (S : Finset ι) (v : ι → Plane) (W : ℝ) (ω : Plane) :
    stripCount S v W (-ω) = stripCount S v W ω := by
  classical
  have he (i : ι) : planeDot (v i) (-ω) = -planeDot (v i) ω := by simp [planeDot]; ring
  simp only [stripCount,he,abs_neg]
theorem stripCount_transfer {ι : Type} (S : Finset ι) (v : ι → Plane)
    {W W' D d : ℝ} (hD : 0 ≤ D) (hv : ∀ i ∈ S, ‖v i‖ ≤ D)
    {ω ω' : Plane} (hd : dist ω ω' ≤ d) (hgap : W'+D*d ≤ W) :
    stripCount S v W' ω' ≤ stripCount S v W ω := by
  classical
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi,hstrip⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hi,?_⟩
  have he : planeDot (v i) ω = planeDot (v i) ω' + planeDot (v i) (ω-ω') := by
    simp [planeDot]; ring
  have hn : ‖ω-ω'‖ ≤ d := by simpa only [dist_eq_norm] using hd
  calc
    |planeDot (v i) ω| ≤ |planeDot (v i) ω'|+|planeDot (v i) (ω-ω')| := by
      rw [he]; exact abs_add_le _ _
    _ ≤ W'+D*d := add_le_add hstrip ((planeDot_abs_le _ _).trans
      (mul_le_mul (hv i hi) hn (norm_nonneg _) hD))
    _ ≤ W := hgap
theorem continuous_quarterTurn : Continuous quarterTurn := by
  unfold quarterTurn
  fun_prop
theorem norm_quarterTurn (v : Plane) : ‖quarterTurn v‖ = ‖v‖ := by
  simpa using norm_quarterTurn_add 0 v
theorem measurable_parallelGoodSet (Q : DyadicSquare) (ρ : Measure Plane)
    (g p : ℕ) (P : CellPath) (W threshold : ℝ) : MeasurableSet (parallelGoodSet Q ρ g p P W threshold) := by
  apply measurableSet_le _ measurable_const
  apply (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
  exact (measurable_stripCount _ _ W).comp
    (continuous_quarterTurn.measurable.comp continuous_subtype_val.measurable)
theorem measurable_projectionGoodSet (Q : DyadicSquare) (ρ : Measure Plane)
    (p u : ℕ) (P : CellPath) (W threshold : ℝ) : MeasurableSet (projectionGoodSet Q ρ p u P W threshold) := by
  apply measurableSet_le _ measurable_const
  apply (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
  exact (measurable_stripCount _ _ W).comp continuous_subtype_val.measurable
theorem parallelTestCount_neg (Q : DyadicSquare) (ρ : Measure Plane)
    (g p : ℕ) (P : CellPath) (W : ℝ) (ω : Plane) :
    parallelTestCount Q ρ g p P W (-ω) = parallelTestCount Q ρ g p P W ω := by
  have he : quarterTurn (-ω) = -quarterTurn ω := by ext i; fin_cases i <;> simp [quarterTurn]
  unfold parallelTestCount
  rw [he,stripCount_neg]
theorem projectionTestCount_neg (Q : DyadicSquare) (ρ : Measure Plane)
    (p u : ℕ) (P : CellPath) (W : ℝ) (ω : Plane) :
    projectionTestCount Q ρ p u P W (-ω) = projectionTestCount Q ρ p u P W ω :=
  stripCount_neg _ _ _ _
theorem parallelTestCount_transfer (Q : DyadicSquare) (ρ : Measure Plane)
    (g p : ℕ) (P : CellPath) {W W' d : ℝ} {ω ω' : Plane}
    (hd : dist ω ω' ≤ d) (hgap : W'+(10/(2:ℝ)^g)*d ≤ W) :
    parallelTestCount Q ρ g p P W' ω' ≤ parallelTestCount Q ρ g p P W ω := by
  classical
  apply stripCount_transfer _ _ (by positivity : 0 ≤ 10/(2:ℝ)^g) _ _ hgap
  · intro c hc
    have hh : ‖(Q.descendant c).center-(Q.descendant P).center‖ < 10/(2:ℝ)^g := by
      simpa only [mem_ball,dist_eq_norm] using (Finset.mem_filter.mp hc).2.2
    exact hh.le
  · simpa only [dist_eq_norm,← quarterTurn_sub,norm_quarterTurn] using hd
theorem projectionTestCount_transfer (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane)
    (p u : ℕ) {P : CellPath} (hP : P.length = p) {W W' d : ℝ} {ω ω' : Plane}
    (hd : dist ω ω' ≤ d) (hgap : W'+(2*Q.side/(2:ℝ)^p)*d ≤ W) :
    projectionTestCount Q ρ p u P W' ω' ≤ projectionTestCount Q ρ p u P W ω := by
  classical
  apply stripCount_transfer _ _ (by positivity : 0 ≤ 2*Q.side/(2:ℝ)^p) _ hd hgap
  intro cc hcc
  have hmem {c : CellPath} (hc : c ∈ projectionTestCells Q ρ p u P) :
      (Q.descendant c).center ∈ (Q.descendant P).carrier := by
    rw [← (Finset.mem_filter.mp hc).2.2]
    exact Q.descendant_subset_take hQ c p ((Q.descendant c).center_mem (Q.descendant_side_pos hQ c))
  have hh := (Q.descendant P).dist_le (Q.descendant_side_pos hQ P).le
    (hmem (Finset.mem_product.mp hcc).1) (hmem (Finset.mem_product.mp hcc).2)
  simpa only [dist_eq_norm,Q.descendant_side,hP,mul_div_assoc] using hh
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem planeDot_sourceDirection_complex (z : ℂ) (θ : ℝ) :
    planeDot (Complex.orthonormalBasisOneI.repr z) (sourceDirection θ) =
      ‖z‖*Real.cos (θ-Complex.arg z) := by
  simp only [planeDot,sourceDirection,Complex.orthonormalBasisOneI_repr_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.add_im,Complex.mul_im,mul_zero,
    sub_zero,add_zero,zero_add,mul_one]
  rw [Real.cos_sub]
  have hc := Complex.norm_mul_cos_arg z
  have hs := Complex.norm_mul_sin_arg z
  rw [← hc,← hs]
  ring
theorem measurableSet_directionStrip (z : Plane) (W : ℝ) :
    MeasurableSet {ω : UnitCircle | |planeDot z (ω:Plane)| ≤ W} := by
  apply measurableSet_le _ measurable_const
  have hc : Continuous (fun ω : UnitCircle => |planeDot z (ω:Plane)|) := by
    unfold planeDot
    fun_prop
  exact hc.measurable
theorem sourceArcLength_strip_linear (z : Plane) (hz : z ≠ 0) {W : ℝ} (hW : 0 ≤ W) :
    sourceArcLength {ω : UnitCircle | |planeDot z (ω:Plane)| ≤ W} ≤
      ENNReal.ofReal (4*Real.pi*(W/‖z‖)) := by
  let c := Complex.orthonormalBasisOneI.repr.symm z
  have hc : Complex.orthonormalBasisOneI.repr c = z := by exact Complex.orthonormalBasisOneI.repr.apply_symm_apply z
  have hn : ‖c‖ = ‖z‖ := Complex.orthonormalBasisOneI.repr.symm.norm_map z
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have he (θ : ℝ) : |planeDot z (sourceDirection θ)| ≤ W ↔
      |Real.cos (θ-Complex.arg c)| ≤ W/‖z‖ := by
    rw [← hc,planeDot_sourceDirection_complex,abs_mul,abs_of_nonneg (norm_nonneg c),hn,hc]
    simpa only [mul_comm] using (le_div_iff₀ (a := |Real.cos (θ-Complex.arg c)|) (b := W) hp).symm
  rw [sourceArcLength,Measure.map_apply continuous_sourceUnitDirection.measurable
    (measurableSet_directionStrip z W),Measure.restrict_apply
    ((measurableSet_directionStrip z W).preimage continuous_sourceUnitDirection.measurable)]
  have hset : sourceUnitDirection ⁻¹' {ω : UnitCircle | |planeDot z (ω:Plane)| ≤ W} ∩
      Ioc 0 (2*Real.pi) =
      {θ : ℝ | θ ∈ Ioc 0 (2*Real.pi) ∧ |Real.cos (θ-Complex.arg c)| ≤ W/‖z‖} := by
    ext θ
    simp only [mem_inter_iff,mem_preimage,mem_ofPred_eq,sourceUnitDirection,he]
    exact and_comm
  rw [hset]
  exact volume_cos_strip ⟨(Complex.neg_pi_lt_arg c).le,Complex.arg_le_pi c⟩
    (div_nonneg hW hp.le)
theorem sourceArcLength_univ : sourceArcLength univ = ENNReal.ofReal (2*Real.pi) := by
  rw [sourceArcLength,Measure.map_apply continuous_sourceUnitDirection.measurable MeasurableSet.univ]
  simp
theorem sourceArcLength_strip (z : Plane) (hz : z ≠ 0) {W : ℝ} (hW : 0 ≤ W) :
    sourceArcLength {ω : UnitCircle | |planeDot z (ω:Plane)| ≤ W} ≤
      ENNReal.ofReal (4*Real.pi*min 1 (W/‖z‖)) := by
  by_cases h : W/‖z‖ ≤ 1
  · rw [min_eq_right h]
    exact sourceArcLength_strip_linear z hz hW
  · rw [min_eq_left (le_of_not_ge h)]
    calc
      _ ≤ sourceArcLength univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal (2*Real.pi) := sourceArcLength_univ
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_pos])
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem sourceArcLength_strip_le_bound (z : Plane) {W : ℝ} (hW : 0 ≤ W) :
    sourceArcLength {ω : UnitCircle | |planeDot z (ω:Plane)| ≤ W} ≤ stripHitBound W z := by
  by_cases hz : z=0
  · simp only [stripHitBound,if_pos hz]
    exact (measure_mono (subset_univ _)).trans_eq sourceArcLength_univ
  · simpa only [stripHitBound,if_neg hz] using sourceArcLength_strip z hz hW
theorem stripCount_lintegral {ι : Type} (S : Finset ι) (v : ι → Plane) (W : ℝ) :
    (∫⁻ ω : UnitCircle, (stripCount S v W (ω:Plane):ℝ≥0∞) ∂sourceArcLength) =
      ∑ i ∈ S, sourceArcLength {ω : UnitCircle | |planeDot (v i) (ω:Plane)| ≤ W} := by
  classical
  let f : ι → UnitCircle → ℝ≥0∞ := fun i =>
    {ω : UnitCircle | |planeDot (v i) (ω:Plane)| ≤ W}.indicator (fun _ => 1)
  have he (ω : UnitCircle) : (stripCount S v W (ω:Plane):ℝ≥0∞) = ∑ i ∈ S, f i ω := by
    rw [stripCount,Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : |planeDot (v i) (ω:Plane)| ≤ W <;> simp [hi,f]
  simp_rw [he]
  rw [lintegral_finsetSum S (fun i _ => measurable_const.indicator (measurableSet_directionStrip (v i) W))]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_indicator (measurableSet_directionStrip (v i) W)]
  simp
theorem stripCount_mean_bound {ι : Type} (S : Finset ι) (v : ι → Plane) {W : ℝ} (hW : 0 ≤ W) :
    (∫⁻ ω : UnitCircle, (stripCount S v W (ω:Plane):ℝ≥0∞) ∂sourceArcLength) ≤
      ∑ i ∈ S, stripHitBound W (v i) := by
  rw [stripCount_lintegral]
  exact Finset.sum_le_sum (fun i _ => sourceArcLength_strip_le_bound (v i) hW)
theorem stripCount_exceptional_bound {ι : Type} (S : Finset ι) (v : ι → Plane)
    {W T : ℝ} (hW : 0 ≤ W) (hT : 0 < T) :
    sourceArcLength {ω : UnitCircle | T < (stripCount S v W (ω:Plane):ℝ)} ≤
      (∑ i ∈ S, stripHitBound W (v i))/ENNReal.ofReal T := by
  have hm : Measurable (fun ω : UnitCircle => (stripCount S v W (ω:Plane):ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp
      ((measurable_stripCount S v W).comp continuous_subtype_val.measurable)
  have hsub : {ω : UnitCircle | T < (stripCount S v W (ω:Plane):ℝ)} ⊆
      {ω : UnitCircle | ENNReal.ofReal T ≤ (stripCount S v W (ω:Plane):ℝ≥0∞)} := by
    intro ω hω
    simpa using ENNReal.ofReal_le_ofReal hω.le
  apply (measure_mono hsub).trans
  apply (meas_ge_le_lintegral_div hm.aemeasurable
    (by positivity : ENNReal.ofReal T ≠ 0) ENNReal.ofReal_ne_top).trans
  gcongr
  exact stripCount_mean_bound S v hW
theorem planeDot_quarterTurn (z ω : Plane) :
    planeDot z (quarterTurn ω) = -planeDot (quarterTurn z) ω := by
  simp [planeDot,quarterTurn]
theorem parallelTestCount_as_strip (Q : DyadicSquare) (ρ : Measure Plane)
    (g p : ℕ) (P : CellPath) (W : ℝ) (ω : Plane) :
    parallelTestCount Q ρ g p P W ω =
      stripCount (parallelTestCells Q ρ g p P)
        (fun c => quarterTurn ((Q.descendant c).center-(Q.descendant P).center)) W ω := by
  classical
  simp only [parallelTestCount,stripCount,planeDot_quarterTurn,abs_neg]
theorem parallelGoodSet_compl_bound (Q : DyadicSquare) (ρ : Measure Plane)
    (g p : ℕ) (P : CellPath) {W T : ℝ} (hW : 0 ≤ W) (hT : 0 < T) :
    sourceArcLength (parallelGoodSet Q ρ g p P W T)ᶜ ≤
      (∑ c ∈ parallelTestCells Q ρ g p P,
        stripHitBound W (quarterTurn ((Q.descendant c).center-(Q.descendant P).center)))/
          ENNReal.ofReal T := by
  have he : (parallelGoodSet Q ρ g p P W T)ᶜ =
      {ω : UnitCircle | T < (stripCount (parallelTestCells Q ρ g p P)
        (fun c => quarterTurn ((Q.descendant c).center-(Q.descendant P).center)) W (ω:Plane):ℝ)} := by
    ext ω
    simp [parallelGoodSet,parallelTestCount_as_strip]
  rw [he]
  exact stripCount_exceptional_bound _ _ hW hT
theorem projectionGoodSet_compl_bound (Q : DyadicSquare) (ρ : Measure Plane)
    (p u : ℕ) (P : CellPath) {W T : ℝ} (hW : 0 ≤ W) (hT : 0 < T) :
    sourceArcLength (projectionGoodSet Q ρ p u P W T)ᶜ ≤
      (∑ cc ∈ (projectionTestCells Q ρ p u P).product (projectionTestCells Q ρ p u P),
        stripHitBound W ((Q.descendant cc.1).center-(Q.descendant cc.2).center))/
          ENNReal.ofReal T := by
  have he : (projectionGoodSet Q ρ p u P W T)ᶜ =
      {ω : UnitCircle | T < (stripCount
        ((projectionTestCells Q ρ p u P).product (projectionTestCells Q ρ p u P))
        (fun cc => (Q.descendant cc.1).center-(Q.descendant cc.2).center) W (ω:Plane):ℝ)} := by
    ext ω
    simp [projectionGoodSet,projectionTestCount]
  rw [he]
  exact stripCount_exceptional_bound _ _ hW hT
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric
theorem DyadicSquare.center_separation (P Q : DyadicSquare)
    (hs : P.side = Q.side) (hd : Disjoint P.carrier Q.carrier) :
    P.side ≤ dist P.center Q.center := by
  by_contra h
  have hh : dist P.center Q.center < P.side := lt_of_not_ge h
  have h0 := abs_lt.mp ((plane_coordinate_dist_le P.center Q.center 0).trans_lt hh)
  have h1 := abs_lt.mp ((plane_coordinate_dist_le P.center Q.center 1).trans_lt hh)
  simp only [DyadicSquare.center,WithLp.ofLp_toLp,Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  let z : Plane := WithLp.toLp 2 ![(P.x+Q.x+P.side)/2,(P.y+Q.y+P.side)/2]
  have hP : z ∈ P.carrier := by
    simp only [DyadicSquare.carrier,mem_ofPred_eq,z,Matrix.cons_val_zero,
      Matrix.cons_val_one]
    constructor
    · linarith
    · exact ⟨by linarith,by linarith,by linarith⟩
  have hQ : z ∈ Q.carrier := by
    simp only [DyadicSquare.carrier,mem_ofPred_eq,z,Matrix.cons_val_zero,
      Matrix.cons_val_one]
    constructor
    · linarith
    · exact ⟨by linarith,by linarith,by linarith⟩
  exact Set.disjoint_left.mp hd hP hQ
theorem dyadic_centers_separated (Q : DyadicSquare) (hQ : 0 < Q.side)
    {n : ℕ} {p q : List (Bool × Bool)} (hp : p.length = n) (hq : q.length = n) (hne : p ≠ q) :
    Q.side/(2:ℝ)^n ≤ dist (Q.descendant p).center (Q.descendant q).center := by
  have hs : (Q.descendant p).side = (Q.descendant q).side := by
    rw [Q.descendant_side,Q.descendant_side,hp,hq]
  have hh := (Q.descendant p).center_separation (Q.descendant q) hs
    (Q.descendants_disjoint hQ (hp.trans hq.symm) hne)
  simpa only [Q.descendant_side,hp] using hh
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
theorem inverse_distance_dyadic {d : ℝ} (hd : 0 < d) (g k : ℕ)
    (hmin : 1/(2:ℝ)^(g+k) ≤ d) :
    1/d ≤ (2:ℝ)^g + ∑ j ∈ Finset.range k,
      if d < 1/(2:ℝ)^(g+j) then (2:ℝ)^(g+j+1) else 0 := by
  induction k with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,add_zero] at *
    apply (div_le_iff₀ hd).mpr
    have hh := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^g)).mp hmin
    nlinarith
  | succ k ih =>
    rw [Finset.sum_range_succ]
    by_cases hcoarse : 1/(2:ℝ)^(g+k) ≤ d
    · have hh := ih hcoarse
      have hnon : 0 ≤ (if d < 1/(2:ℝ)^(g+k) then (2:ℝ)^(g+k+1) else 0) := by
        split_ifs <;> positivity
      linarith
    · rw [if_pos (lt_of_not_ge hcoarse)]
      have hfine : 1/d ≤ (2:ℝ)^(g+k+1) := by
        apply (div_le_iff₀ hd).mpr
        have hh := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(g+(k+1)))).mp hmin
        simpa only [Nat.add_assoc,mul_comm] using hh
      have hsum : 0 ≤ ∑ j ∈ Finset.range k,
          if d < 1/(2:ℝ)^(g+j) then (2:ℝ)^(g+j+1) else 0 := by
        apply Finset.sum_nonneg
        intro j _
        split_ifs <;> positivity
      have hg : 0 < (2:ℝ)^g := by positivity
      linarith
theorem sum_inverse_distance_dyadic {ι : Type} (S : Finset ι) (d : ι → ℝ)
    (g k : ℕ) (hd : ∀ i ∈ S, 0 < d i) (hmin : ∀ i ∈ S, 1/(2:ℝ)^(g+k) ≤ d i) :
    ∑ i ∈ S, 1/d i ≤ (S.card:ℝ)*(2:ℝ)^g +
      ∑ j ∈ Finset.range k, ((S.filter fun i => d i < 1/(2:ℝ)^(g+j)).card:ℝ)*(2:ℝ)^(g+j+1) := by
  classical
  calc
    _ ≤ ∑ i ∈ S, ((2:ℝ)^g + ∑ j ∈ Finset.range k,
        if d i < 1/(2:ℝ)^(g+j) then (2:ℝ)^(g+j+1) else 0) :=
      Finset.sum_le_sum (fun i hi => inverse_distance_dyadic (hd i hi) g k (hmin i hi))
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_comm]
      simp only [Finset.sum_const,nsmul_eq_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter]
      simp
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
theorem parallel_inverse_distance_sum (Q : DyadicSquare) (hQ : Q.side = 1)
    (ρ : Measure Plane) {g p : ℕ} (hgp : g ≤ p) {P : CellPath} (hP : P.length = p) :
    ∑ c ∈ (parallelTestCells Q ρ g p P).erase P,
        1/dist (Q.descendant c).center (Q.descendant P).center ≤
      ((parallelTestCells Q ρ g p P).card:ℝ)*(2:ℝ)^g +
        ∑ j ∈ Finset.range (p-g),
          ((occupiedCenterCells Q ρ p (Q.descendant P).center (1/(2:ℝ)^(g+j))).card:ℝ)*
            (2:ℝ)^(g+j+1) := by
  classical
  let S := (parallelTestCells Q ρ g p P).erase P
  let d := fun c => dist (Q.descendant c).center (Q.descendant P).center
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  have hsep (c : CellPath) (hc : c ∈ S) : 1/(2:ℝ)^p ≤ d c := by
    have hc' := Finset.mem_of_mem_erase hc
    have hl := (mem_dyadicPaths p c).mp (Finset.mem_filter.mp hc').1
    simpa only [hQ] using dyadic_centers_separated Q hside hl hP (Finset.ne_of_mem_erase hc)
  have hd (c : CellPath) (hc : c ∈ S) : 0 < d c :=
    lt_of_lt_of_le (by positivity : 0 < 1/(2:ℝ)^p) (hsep c hc)
  have hh := sum_inverse_distance_dyadic S d g (p-g) hd (fun c hc => by
    simpa only [Nat.add_sub_of_le hgp] using hsep c hc)
  apply hh.trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card (Finset.erase_subset P (parallelTestCells Q ρ g p P))
  · apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro c hc
    obtain ⟨hc,hdc⟩ := Finset.mem_filter.mp hc
    have hc' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hc)
    exact Finset.mem_filter.mpr ⟨hc'.1,hc'.2.1,hdc⟩
theorem parallel_inverse_distance_profile (Q : DyadicSquare) (hQ : Q.side = 1)
    (ρ : Measure Plane) (m : ℝ → ℝ) (N : ℕ) (lam : ℝ)
    (hpack : ∀ g p : ℕ, g ≤ p → p ≤ N → ∀ x : Plane, ∀ C₀ : ℝ, 0 ≤ C₀ →
      ((occupiedCenterCells Q ρ p x (C₀/(2:ℝ)^g)).card:ℝ) ≤
        (4*(C₀+1)^2)*((2:ℝ)^N)^(m p-m g+6*lam))
    {g p : ℕ} (hgp : g ≤ p) (hpN : p ≤ N) {P : CellPath} (hP : P.length = p) :
    ∑ c ∈ (parallelTestCells Q ρ g p P).erase P,
        1/dist (Q.descendant c).center (Q.descendant P).center ≤
      484*(((2:ℝ)^N)^(m p-m g+6*lam)*(2:ℝ)^g +
        ∑ j ∈ Finset.range (p-g),
          ((2:ℝ)^N)^(m p-m (g+j)+6*lam)*(2:ℝ)^(g+j+1)) := by
  classical
  apply (parallel_inverse_distance_sum Q hQ ρ hgp hP).trans
  rw [mul_add,Finset.mul_sum]
  apply add_le_add
  · have hh := hpack g p hgp hpN (Q.descendant P).center 10 (by norm_num)
    change ((parallelTestCells Q ρ g p P).card:ℝ) ≤ _ at hh
    norm_num at hh
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (2:ℝ)^g)
  · apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hh := hpack (g+j) p (by omega) hpN (Q.descendant P).center 1 (by norm_num)
    norm_num at hh
    have hpos : 0 ≤ ((2:ℝ)^N)^(m p-m (g+j)+6*lam) := by positivity
    have hh' : ((occupiedCenterCells Q ρ p (Q.descendant P).center (1/(2:ℝ)^(g+j))).card:ℝ) ≤
        484*((2:ℝ)^N)^(m p-m (g+j)+6*lam) := by
      simp only [one_div]
      linarith
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right hh' (by positivity : 0 ≤ (2:ℝ)^(g+j+1))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped ENNReal
theorem retainedClassLabels_count (Q : DyadicSquare) (μ : Measure Plane)
    (N B : ℕ) (t : ℝ≥0∞) : (retainedClassLabels Q μ N B t).card ≤
      (2*N+1)^(N/B+1)*(4*N+1) := by
  exact (Finset.card_filter_le _ _).trans (regularization_label_count Q μ N B)
theorem retainedClass_mass_lower (Q : DyadicSquare) (μ : Measure Plane)
    {N B : ℕ} {t : ℝ≥0∞} {T : List ℕ} (hT : T ∈ retainedClassLabels Q μ N B t) :
    t ≤ classMeasure Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) T univ :=
  (Finset.mem_filter.mp hT).2
theorem retainedClassUnion_mass (Q : DyadicSquare) (hQ : 0 < Q.side) (μ : Measure Plane)
    (N B : ℕ) (t : ℝ≥0∞) : μ (retainedClassUnion Q μ N B t) =
      ∑ T ∈ retainedClassLabels Q μ N B t,
        classMeasure Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) T univ := by
  classical
  simp only [classMeasure,Measure.restrict_apply_univ]
  apply measure_biUnion_finset
  · intro T _ U _ hne
    apply leafUnion_disjoint Q hQ (N := N)
    · exact fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact classLeaves_disjoint _ _ hne
  · intro T _; exact leafUnion_measurable Q _
theorem retainedClass_mass_sum_le_one (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsProbabilityMeasure μ] (N B : ℕ) (t : ℝ≥0∞) :
    (∑ T ∈ retainedClassLabels Q μ N B t,
      classMeasure Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) T univ) ≤ 1 := by
  rw [← retainedClassUnion_mass Q hQ μ N B t]
  exact prob_le_one
theorem retainedClass_discard_mass (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) (hcarry : μ Q.carrierᶜ = 0) (N B : ℕ) (t : ℝ≥0∞) :
    μ (retainedClassUnion Q μ N B t)ᶜ ≤
      (4:ℝ≥0∞)^N * ((2:ℝ≥0∞)^(4*N))⁻¹ +
      (((2*N+1)^(N/B+1)*(4*N+1):ℕ):ℝ≥0∞)*t := by
  classical
  let L := regularizationLeaves Q μ N
  let F := regularizationLabel Q μ N B
  let D := (L.image F).filter fun T => classMeasure Q μ L F T univ < t
  let bad := ⋃ T ∈ D, leafUnion Q (classLeaves L F T)
  have hcover : (retainedClassUnion Q μ N B t)ᶜ ⊆
      (leafUnion Q (dyadicPaths N \ L) ∪ bad) ∪ Q.carrierᶜ := by
    intro z hz
    by_cases hQz : z ∈ Q.carrier
    · obtain ⟨p,hp,hzp⟩ := Q.mem_descendant_at_depth N hQz
      by_cases hpL : p ∈ L
      · have hbad : classMeasure Q μ L F (F p) univ < t := by
          by_contra h
          apply hz
          exact mem_iUnion₂.mpr ⟨F p, Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨p,hpL,rfl⟩,not_lt.mp h⟩,
            mem_iUnion₂.mpr ⟨p,Finset.mem_filter.mpr ⟨hpL,rfl⟩,hzp⟩⟩
        exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨F p, Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨p,hpL,rfl⟩,hbad⟩,
          mem_iUnion₂.mpr ⟨p,Finset.mem_filter.mpr ⟨hpL,rfl⟩,hzp⟩⟩))
      · exact Or.inl (Or.inl (mem_iUnion₂.mpr ⟨p,Finset.mem_sdiff.mpr ⟨hp,hpL⟩,hzp⟩))
    · exact Or.inr hQz
  calc
    _ ≤ μ ((leafUnion Q (dyadicPaths N \ L) ∪ bad) ∪ Q.carrierᶜ) := measure_mono hcover
    _ ≤ μ (leafUnion Q (dyadicPaths N \ L) ∪ bad) + μ Q.carrierᶜ := measure_union_le _ _
    _ = μ (leafUnion Q (dyadicPaths N \ L) ∪ bad) := by rw [hcarry,add_zero]
    _ ≤ μ (leafUnion Q (dyadicPaths N \ L)) + μ bad := measure_union_le _ _
    _ ≤ (4:ℝ≥0∞)^N * ((2:ℝ≥0∞)^(4*N))⁻¹ + ((L.image F).card:ℝ≥0∞)*t :=
      add_le_add (discarded_leaves_mass Q hQ μ N _) (discarded_classes_mass Q μ L F t)
    _ ≤ _ := by
      apply add_le_add_right
      apply mul_le_mul_left
      exact_mod_cast regularization_label_count Q μ N B
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Metric
open scoped ENNReal
theorem dyadic_rpow_scale {N : ℕ} (hN : 0 < N) (n : ℕ) (s : ℝ) :
    ((2:ℝ)^N)^(-s*(n:ℝ)/(N:ℝ)) = (((2:ℝ)^n)^s)⁻¹ := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : (N:ℝ)*(-s*(n:ℝ)/(N:ℝ)) = -((n:ℝ)*s) := by field_simp
  rw [he,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
theorem dyadic_cell_frostman_profile_bound (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsFiniteMeasure μ] {s C : ℝ} (hC : 0 ≤ C)
    (hball : ∀ x : Plane, ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C*r^s))
    {N : ℕ} (hN : 0 < N) (p : CellPath) :
    (μ (Q.descendant p).carrier).toReal ≤
      (C*(3*Q.side)^s)*((2:ℝ)^N)^(-s*(p.length:ℝ)/(N:ℝ)) := by
  have hb := dyadic_cell_frostman_bound Q hQ μ hball p
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  have hP : 0 < (Q.descendant p).side := Q.descendant_side_pos hQ p
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ C*(3*(Q.descendant p).side)^s)] at hh
  apply hh.trans_eq
  rw [Q.descendant_side,dyadic_rpow_scale hN]
  rw [show 3*(Q.side/(2:ℝ)^p.length) = (3*Q.side)/(2:ℝ)^p.length by ring,
    Real.div_rpow (by positivity) (by positivity)]
  ring
theorem fixed_constant_absorbed {lam : ℝ} (hlam : 0 < lam) (C : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, C ≤ ((2:ℝ)^N)^lam := by
  have hb : 1 < (2:ℝ)^lam := Real.one_lt_rpow (by norm_num) hlam
  obtain ⟨N₀,hN₀⟩ := pow_unbounded_of_one_lt C hb
  refine ⟨N₀,fun N hN => ?_⟩
  have hh := hN₀.le.trans (pow_le_pow_right₀ hb.le hN)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm,
    Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)] at hh
  exact hh
theorem retained_label_real_mass_lower (Q : DyadicSquare) (μ : Measure Plane)
    [IsFiniteMeasure μ] {N B : ℕ} {p : CellPath} {lam : ℝ}
    (hp : regularizationLabel Q μ N B p ∈ retainedClassLabels Q μ N B
      (ENNReal.ofReal (((2:ℝ)^N)^(-lam)))) :
    ((2:ℝ)^N)^(-lam) ≤ (classMeasure Q μ (regularizationLeaves Q μ N)
      (regularizationLabel Q μ N B) (regularizationLabel Q μ N B p) univ).toReal := by
  have hm := retainedClass_mass_lower Q μ hp
  simp only [classMeasure,Measure.restrict_apply_univ] at hm ⊢
  have hh := ENNReal.toReal_mono (measure_ne_top μ _) hm
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ ((2:ℝ)^N)^(-lam))] using hh
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
theorem dyadic_power_as_R {N : ℕ} (hN : 0 < N) (n : ℕ) :
    (2:ℝ)^n = ((2:ℝ)^N)^((n:ℝ)/(N:ℝ)) := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : (N:ℝ)*((n:ℝ)/(N:ℝ)) = n := mul_div_cancel₀ (n : ℝ) hn
  rw [he,Real.rpow_natCast]
theorem angular_profile_weight (m : ℝ → ℝ) {N : ℕ} (hN : 0 < N)
    (lam : ℝ) {g h p : ℕ} (hgh : g ≤ h) (hhp : h ≤ p) :
    (((2:ℝ)^N)^(m p-m h+6*lam)*(2:ℝ)^h)/(2:ℝ)^p ≤
      ((2:ℝ)^N)^(height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) g p+6*lam) := by
  let R : ℝ := (2:ℝ)^N
  have hRp : 0 < R := by dsimp [R]; positivity
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  rw [dyadic_power_as_R hN h,dyadic_power_as_R hN p,
    ← Real.rpow_add hRp,← Real.rpow_sub hRp]
  apply Real.rpow_le_rpow_of_exponent_le hR
  have hh := intervalMin_le (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) hgh hhp
  dsimp [height]
  linarith
theorem angular_profile_dyadic_sum (m : ℝ → ℝ) {N : ℕ} (hN : 0 < N)
    (lam : ℝ) {g p : ℕ} (hgp : g ≤ p) :
    ((((2:ℝ)^N)^(m p-m g+6*lam)*(2:ℝ)^g +
      ∑ j ∈ Finset.range (p-g),
        ((2:ℝ)^N)^(m p-m (g+j)+6*lam)*(2:ℝ)^(g+j+1)))/(2:ℝ)^p ≤
      (1+2*(p-g:ℕ))*((2:ℝ)^N)^(height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) g p+6*lam) := by
  let Z := ((2:ℝ)^N)^(height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) g p+6*lam)
  rw [add_div,Finset.sum_div]
  have hbase := angular_profile_weight m hN lam (g := g) le_rfl hgp
  have hsum : (∑ j ∈ Finset.range (p-g),
      (((2:ℝ)^N)^(m p-m (g+j)+6*lam)*(2:ℝ)^(g+j+1))/(2:ℝ)^p) ≤
        (p-g:ℕ)*(2*Z) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (p-g), (2*Z) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have hh := angular_profile_weight m hN lam (g := g) (h := g+j) (p := p) (by omega) (by omega)
        rw [pow_succ]
        have he : (((2:ℝ)^N)^(m p-m (g+j)+6*lam)*((2:ℝ)^(g+j)*2))/(2:ℝ)^p =
            2*((((2:ℝ)^N)^(m p-m (g+j)+6*lam)*(2:ℝ)^(g+j))/(2:ℝ)^p) := by ring
        rw [he]
        simp only [Nat.cast_add] at hh
        change _ ≤ Z at hh
        linarith
      _ = _ := by simp
  change _ ≤ (1+2*(p-g:ℕ))*Z
  change _ ≤ Z at hbase
  linarith
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem stripHitBound_sum_diagonal {ι : Type} [DecidableEq ι]
    (S : Finset ι) (a : ι) (v : ι → Plane) (ha : v a = 0)
    (hv : ∀ i ∈ S.erase a, v i ≠ 0) {W : ℝ} (hW : 0 ≤ W) :
    ∑ i ∈ S, stripHitBound W (v i) ≤
      ENNReal.ofReal (2*Real.pi+4*Real.pi*W*(∑ i ∈ S.erase a, 1/‖v i‖)) := by
  have hh : ∑ i ∈ S.erase a, stripHitBound W (v i) ≤
      ∑ i ∈ S.erase a, ENNReal.ofReal (4*Real.pi*W*(1/‖v i‖)) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [stripHitBound,if_neg (hv i hi)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 4*Real.pi*(W/‖v i‖) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = _ := by ring
  have he : (∑ i ∈ S.erase a, ENNReal.ofReal (4*Real.pi*W*(1/‖v i‖))) =
      ENNReal.ofReal (4*Real.pi*W*(∑ i ∈ S.erase a, 1/‖v i‖)) := by
    rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg]
    intro i _; positivity
  rw [he] at hh
  calc
    _ ≤ ∑ i ∈ insert a (S.erase a), stripHitBound W (v i) :=
      Finset.sum_le_sum_of_subset (by intro i hi; by_cases h : i=a <;> simp [h,hi])
    _ = ENNReal.ofReal (2*Real.pi) + ∑ i ∈ S.erase a, stripHitBound W (v i) := by
      rw [Finset.sum_insert (Finset.notMem_erase a S),ha]
      simp [stripHitBound]
    _ ≤ _ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add_right hh _
theorem parallel_strip_sum_inverse (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) (g p : ℕ) {P : CellPath} (hP : P.length = p)
    {W : ℝ} (hW : 0 ≤ W) :
    ∑ c ∈ parallelTestCells Q ρ g p P,
      stripHitBound W (quarterTurn ((Q.descendant c).center-(Q.descendant P).center)) ≤
      ENNReal.ofReal (2*Real.pi+4*Real.pi*W*
        (∑ c ∈ (parallelTestCells Q ρ g p P).erase P,
          1/dist (Q.descendant c).center (Q.descendant P).center)) := by
  classical
  have hh := stripHitBound_sum_diagonal (parallelTestCells Q ρ g p P) P
    (fun c => quarterTurn ((Q.descendant c).center-(Q.descendant P).center))
    (by simp [quarterTurn]) ?_ hW
  · simpa only [norm_quarterTurn,dist_eq_norm] using hh
  intro c hc hz
  have hl := (mem_dyadicPaths p c).mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc)).1
  have hs := dyadic_centers_separated Q hQ hl hP (Finset.ne_of_mem_erase hc)
  have hn : dist (Q.descendant c).center (Q.descendant P).center = 0 := by
    rw [dist_eq_norm,← norm_quarterTurn,hz,norm_zero]
  rw [hn] at hs
  exact (not_le_of_gt (by positivity : 0 < Q.side/(2:ℝ)^p)) hs
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem stripHitBound_quarterTurn (W : ℝ) (z : Plane) :
    stripHitBound W (quarterTurn z) = stripHitBound W z := by
  have hz : quarterTurn z = 0 ↔ z = 0 := by
    rw [← norm_eq_zero, norm_quarterTurn,norm_eq_zero]
  simp only [stripHitBound,hz,norm_quarterTurn]
theorem projection_center_mem (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) (p u : ℕ) (P : CellPath) {c : CellPath}
    (hc : c ∈ projectionTestCells Q ρ p u P) :
    (Q.descendant c).center ∈ (Q.descendant P).carrier := by
  rw [← (Finset.mem_filter.mp hc).2.2]
  exact Q.descendant_subset_take hQ c p
    ((Q.descendant c).center_mem (Q.descendant_side_pos hQ c))
theorem projection_cells_subset_parallel (Q : DyadicSquare) (hQ : Q.side = 1)
    (ρ : Measure Plane) (p u : ℕ) {P : CellPath} (hP : P.length = p)
    {a : CellPath} (ha : a ∈ projectionTestCells Q ρ p u P) :
    projectionTestCells Q ρ p u P ⊆ parallelTestCells Q ρ p u a := by
  classical
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  intro c hc
  refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1,(Finset.mem_filter.mp hc).2.1,?_⟩
  have hd := (Q.descendant P).dist_le (Q.descendant_side_pos hside P).le
    (projection_center_mem Q hside ρ p u P hc) (projection_center_mem Q hside ρ p u P ha)
  rw [Q.descendant_side,hP,hQ] at hd
  change dist (Q.descendant c).center (Q.descendant a).center < _
  exact hd.trans_lt (by
    rw [mul_one_div]
    exact div_lt_div_of_pos_right (by norm_num) (by positivity))
theorem projection_cells_subset_ball (Q : DyadicSquare) (hQ : Q.side = 1)
    (ρ : Measure Plane) (p u : ℕ) {P : CellPath} (hP : P.length = p) :
    projectionTestCells Q ρ p u P ⊆
      occupiedCenterCells Q ρ u (Q.descendant P).center (3/(2:ℝ)^p) := by
  classical
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  intro c hc
  refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1,(Finset.mem_filter.mp hc).2.1,?_⟩
  have hd := (Q.descendant P).dist_le (Q.descendant_side_pos hside P).le
    (projection_center_mem Q hside ρ p u P hc)
    ((Q.descendant P).center_mem (Q.descendant_side_pos hside P))
  rw [Q.descendant_side,hP,hQ] at hd
  change dist (Q.descendant c).center (Q.descendant P).center < _
  exact hd.trans_lt (by
    rw [mul_one_div]
    exact div_lt_div_of_pos_right (by norm_num) (by positivity))
theorem projection_strip_sum_rows (Q : DyadicSquare) (hQ : Q.side = 1)
    (ρ : Measure Plane) (p u : ℕ) {P : CellPath} (hP : P.length = p) (W : ℝ) :
    ∑ cc ∈ (projectionTestCells Q ρ p u P).product (projectionTestCells Q ρ p u P),
      stripHitBound W ((Q.descendant cc.1).center-(Q.descendant cc.2).center) ≤
    ∑ a ∈ projectionTestCells Q ρ p u P,
      ∑ c ∈ parallelTestCells Q ρ p u a,
        stripHitBound W (quarterTurn ((Q.descendant c).center-(Q.descendant a).center)) := by
  classical
  change (∑ cc ∈ (projectionTestCells Q ρ p u P) ×ˢ (projectionTestCells Q ρ p u P),
    stripHitBound W ((Q.descendant cc.1).center-(Q.descendant cc.2).center)) ≤ _
  rw [Finset.sum_product]
  apply Finset.sum_le_sum
  intro a ha
  have he (c : CellPath) :
      stripHitBound W ((Q.descendant a).center-(Q.descendant c).center) =
      stripHitBound W (quarterTurn ((Q.descendant c).center-(Q.descendant a).center)) := by
    rw [stripHitBound_quarterTurn]
    simp only [stripHitBound,sub_eq_zero,norm_sub_rev]
    simp only [eq_comm]
  simp_rw [he]
  exact Finset.sum_le_sum_of_subset (projection_cells_subset_parallel Q hQ ρ p u hP ha)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Filter
open scoped Topology ENNReal
theorem thin_leaf_loss_identity (N : ℕ) :
    (4:ENNReal)^N*((2:ENNReal)^(4*N))⁻¹ = ENNReal.ofReal (((2:ℝ)^N)^(-2:ℝ)) := by
  have htwo : (2:ENNReal) ≠ 0 := by norm_num
  have htwofin : (2:ENNReal) ≠ ⊤ := by norm_num
  have hleft : (4:ENNReal)^N*((2:ENNReal)^(4*N))⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (ENNReal.inv_ne_top.mpr (pow_ne_zero _ htwo))
  rw [← ENNReal.ofReal_toReal hleft]
  apply congrArg ENNReal.ofReal
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat]
  rw [Real.rpow_neg (by positivity),Real.rpow_two]
  have h4 : (4:ℝ)^N = ((2:ℝ)^N)^2 := by rw [← pow_mul, Nat.mul_comm N 2, pow_mul]; norm_num
  have hpow : (2:ℝ)^(4*N) = ((2:ℝ)^N)^4 := by rw [Nat.mul_comm 4 N,pow_mul]
  rw [h4,hpow]
  field_simp
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
theorem fixed_linear_subpower (C : ℝ) (hC : 0 ≤ C) {e : ℝ} (he : 0 < e) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, C*(1+2*(N:ℝ)) ≤ ((2:ℝ)^N)^e := by
  obtain ⟨N₁,hN₁⟩ := fixed_constant_absorbed (half_pos he) C
  obtain ⟨N₂,hN₂⟩ := fixed_polynomial_subpower 1 (half_pos he)
  refine ⟨max N₁ N₂,?_⟩
  intro N hN
  have hc := hN₁ N ((le_max_left _ _).trans hN)
  have hp := hN₂ N ((le_max_right _ _).trans hN)
  simp only [pow_one] at hp
  have hlin : 1+2*(N:ℝ) ≤ ((2:ℝ)^N)^(e/2) := by
    have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
    linarith
  calc
    _ ≤ C*((2:ℝ)^N)^(e/2) := mul_le_mul_of_nonneg_left hlin hC
    _ ≤ ((2:ℝ)^N)^(e/2)*((2:ℝ)^N)^(e/2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
theorem angular_ratio_absorption {N : ℕ} {K lam sig C : ℝ}
    (hlam : 0 < lam) (hsig : 0 < sig)
    (hC : C ≤ ((2:ℝ)^N)^(lam+sig)) :
    (C*((2:ℝ)^N)^(K+1000*sig+12*lam))/
        ((2:ℝ)^N)^(K+2000*(lam+sig)) ≤ ((2:ℝ)^N)^(-(lam+sig)) := by
  have hRp : 0 < (2:ℝ)^N := by positivity
  calc
    _ ≤ (((2:ℝ)^N)^(lam+sig)*((2:ℝ)^N)^(K+1000*sig+12*lam))/
        ((2:ℝ)^N)^(K+2000*(lam+sig)) := by gcongr
    _ = ((2:ℝ)^N)^((lam+sig)+(K+1000*sig+12*lam)-(K+2000*(lam+sig))) := by
      rw [← Real.rpow_add hRp,← Real.rpow_sub hRp]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
theorem finiteRampProfile_affine_block (d c : ℕ → ℝ) (hd : Antitone d)
    {K i : ℕ} (hi : i < K) {u v : ℝ} (hu : d (i+1) ≤ u) (huv : u ≤ v) (hv : v ≤ d i) :
    finiteRampProfile d c K v - finiteRampProfile d c K u = c i*(v-u) := by
  classical
  simp only [finiteRampProfile,← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · simp only [intervalRamp,min_eq_left hv,min_eq_right (hu.trans huv),
      min_eq_left (huv.trans hv),min_eq_right hu]
    ring
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [intervalRamp_of_le (hd (Nat.le_succ j)) (hv.trans (hd (by omega : j+1 ≤ i))),
        intervalRamp_of_le (hd (Nat.le_succ j)) ((huv.trans hv).trans (hd (by omega : j+1 ≤ i)))]
      ring
    · rw [intervalRamp_of_ge (hd (Nat.le_succ j)) ((hd (by omega : i+1 ≤ j)).trans (hu.trans huv)),
        intervalRamp_of_ge (hd (Nat.le_succ j)) ((hd (by omega : i+1 ≤ j)).trans hu)]
      ring
theorem sourceProfile_affine_on_blocks (Q : DyadicSquare) (μ : MeasureTheory.Measure Plane)
    (N B : ℕ) (p : CellPath) {i : ℕ} (hi : i < N/B+1) :
    ∃ a b : ℝ, ∀ u : ℝ, (blockDepth N B (i+1):ℝ) ≤ u → u ≤ (blockDepth N B i:ℝ) →
      sourceProfile Q μ N B p u = a*u+b := by
  let d := fun j => (blockDepth N B j:ℝ)
  let c := fun j => blockSlope (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) N B j p
  refine ⟨c i,sourceProfile Q μ N B p (d (i+1))-c i*d (i+1),?_⟩
  intro u hlo hhi
  have hh := finiteRampProfile_affine_block d c
    (fun _ _ h => Nat.cast_le.mpr (blockDepth_antitone N B h)) hi (le_refl (d (i+1))) hlo hhi
  change sourceProfile Q μ N B p u - sourceProfile Q μ N B p (d (i+1)) = _ at hh
  linarith
theorem sourceProfile_adjusted_lipschitz (Q : DyadicSquare) (μ : MeasureTheory.Measure Plane)
    {N B : ℕ} (hN : 0 < N) (hB : 0 < B) (p : CellPath)
    {u v : ℝ} (hu : 0 ≤ u) (huN : u ≤ N) (hv : 0 ≤ v) (hvN : v ≤ N) :
    |(sourceProfile Q μ N B p v-v/(N:ℝ))-(sourceProfile Q μ N B p u-u/(N:ℝ))| ≤ |v-u|/(N:ℝ) := by
  classical
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonneg (sub_nonneg.mpr huv)]
    exact regularizedProfile_adjusted_increment hN
      (show regularizationLeaves Q μ N ⊆ dyadicPaths N from Finset.filter_subset _ _)
      (regularizationLabel Q μ N B) hB p hu huv hvN
  · rw [abs_sub_comm (sourceProfile Q μ N B p v-v/(N:ℝ)),abs_sub_comm v u,
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact regularizedProfile_adjusted_increment hN
      (show regularizationLeaves Q μ N ⊆ dyadicPaths N from Finset.filter_subset _ _)
      (regularizationLabel Q μ N B) hB p hv hvu huN
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem actual_profile_regularization (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsProbabilityMeasure μ] (hcarry : μ Q.carrierᶜ = 0)
    {δ C lam : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam)
    (hball : ∀ x : Plane, ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C*r^(1+δ))) :
    ∃ H N₀ : ℕ, 0 < H ∧ (H:ℝ) ≤ 1/lam+2 ∧ ∀ N ≥ N₀,
      let B := N/H
      let t := ENNReal.ofReal (((2:ℝ)^N)^(-lam))
      let L := regularizationLeaves Q μ N
      let F := regularizationLabel Q μ N B
      (retainedClassLabels Q μ N B t).card ≤ (4*N+1)^(2*H+1) ∧
      μ (retainedClassUnion Q μ N B t)ᶜ ≤ ENNReal.ofReal (((2:ℝ)^N)^(-2:ℝ))+
        (((4*N+1)^(2*H+1):ℕ):ENNReal)*t ∧
      ∀ T ∈ retainedClassLabels Q μ N B t,
        t ≤ classMeasure Q μ L F T univ ∧
        ∃ m : ℝ → ℝ, RegularizedProfileData Q (normalizedClass Q μ L F T) N B δ lam m := by
  classical
  obtain ⟨H,N₁,hH,hHbound,hscales⟩ := exists_bounded_regularization_control hlam
  obtain ⟨N₂,hconst⟩ := fixed_constant_absorbed hlam (C*(3*Q.side)^(1+δ))
  refine ⟨H,max H (max N₁ N₂),hH,hHbound,?_⟩
  intro N hN
  dsimp only
  have hNH : H ≤ N := (le_max_left _ _).trans hN
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₂ : N₂ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hs := hscales N hN₁
  have hc : (2*N+1)^(N/(N/H)+1)*(4*N+1) ≤ (4*N+1)^(2*H+1) := by
    rw [pow_succ (4*N+1) (2*H)]
    apply Nat.mul_le_mul_right
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hs.2.2.1)
  refine ⟨(retainedClassLabels_count Q μ N (N/H) _).trans hc,?_,?_⟩
  · have hh := retainedClass_discard_mass Q hQ μ hcarry N (N/H)
      (ENNReal.ofReal (((2:ℝ)^N)^(-lam)))
    rw [thin_leaf_loss_identity] at hh
    apply hh.trans
    apply add_le_add_right
    apply mul_le_mul_left
    exact_mod_cast hc
  · intro T hT
    refine ⟨retainedClass_mass_lower Q μ hT,?_⟩
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hT).1
    subst T
    refine ⟨sourceProfile Q μ N (N/H) p,?_⟩
    refine ⟨regularization_class_probability Q hQ μ N (N/H) hp,
      regularizedProfile_continuous _ _ _ _ _ _,regularizedProfile_zero _ _ _ _ _ _,
      ?_,?_,?_,?_,?_,?_⟩
    · intro u v hu huv hv
      exact regularizedProfile_increment hs.1
        (show regularizationLeaves Q μ N ⊆ dyadicPaths N from Finset.filter_subset _ _)
        (regularizationLabel Q μ N (N/H)) hs.2.1 p hu huv hv
    · exact fun i hi => sourceProfile_affine_on_blocks Q μ N (N/H) p hi
    · intro n hn P hP hpos
      exact sourceClass_occupied_comparison Q hQ μ hs.1 hs.2.1 hs.2.2.2.1 hs.2.2.2.2 hp hn hP hpos
    · intro n hn
      refine ⟨?_,sourceProfile_upper Q μ hs.1 hs.2.1 p (Nat.cast_nonneg n) (Nat.cast_le.mpr hn)⟩
      apply sourceProfile_frostman_lower Q hQ μ hs.1 hs.2.1 hs.2.2.2.1 hs.2.2.2.2 hp
        (retained_label_real_mass_lower Q μ hT) _ hn
      intro k hk P hP
      have hh := dyadic_cell_frostman_profile_bound Q hQ μ hC hball hs.1 P
      rw [hP] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (hconst N hN₂) (by positivity))
    · exact fun u v hu huN hv hvN => sourceProfile_adjusted_lipschitz Q μ hs.1 hs.2.1 p hu huN hv hvN
    · exact fun g p' hgp hpN x C₀ hC₀ =>
        sourceClass_local_count Q hQ μ hs.1 hs.2.1 hs.2.2.2.1 hs.2.2.2.2 hp hgp hpN x hC₀
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem regularized_parallel_inverse_scaled (Q : DyadicSquare) (hQ : Q.side = 1)
    (ρ : Measure Plane) {m : ℝ → ℝ} {N B : ℕ} {δ lam : ℝ}
    (hr : RegularizedProfileData Q ρ N B δ lam m) (hN : 0 < N)
    {g p : ℕ} (hgp : g ≤ p) (hpN : p ≤ N) {P : CellPath} (hP : P.length = p) :
    (∑ c ∈ (parallelTestCells Q ρ g p P).erase P,
      1/dist (Q.descendant c).center (Q.descendant P).center)/(2:ℝ)^p ≤
      484*(1+2*(N:ℝ))*((2:ℝ)^N)^
        (height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) g p+6*lam) := by
  have hpack := hr.packing
  simp only [hQ,div_one] at hpack
  have hi := parallel_inverse_distance_profile Q hQ ρ m N lam hpack hgp hpN hP
  have hs := angular_profile_dyadic_sum m hN lam hgp
  have hn : ((p-g:ℕ):ℝ) ≤ N := by exact_mod_cast (show p-g ≤ N by omega)
  have hp : 0 < (2:ℝ)^p := by positivity
  apply (div_le_div_of_nonneg_right hi hp.le).trans
  rw [mul_div_assoc]
  calc
    _ ≤ 484*((1+2*(p-g:ℕ))*((2:ℝ)^N)^
        (height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) g p+6*lam)) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ ≤ _ := by rw [← mul_assoc]; gcongr
theorem regularized_parallel_strip_sum (Q : DyadicSquare) (hQ : Q.side = 1)
    (ρ : Measure Plane) {m : ℝ → ℝ} {N B : ℕ} {δ lam sig : ℝ}
    (hr : RegularizedProfileData Q ρ N B δ lam m) (hN : 0 < N)
    (hlam : 0 < lam) (hsig : 0 < sig)
    {g p : ℕ} (hgp : g ≤ p) (hpN : p ≤ N) {P : CellPath} (hP : P.length = p) :
    ∑ c ∈ parallelTestCells Q ρ g p P,
      stripHitBound (2/(2:ℝ)^p*((2:ℝ)^N)^(1000*sig))
        (quarterTurn ((Q.descendant c).center-(Q.descendant P).center)) ≤
      ENNReal.ofReal ((3874*Real.pi)*(1+2*(N:ℝ))*((2:ℝ)^N)^
        (height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) g p+1000*sig+6*lam)) := by
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  apply (parallel_strip_sum_inverse Q hside ρ g p hP (by positivity)).trans
  apply ENNReal.ofReal_le_ofReal
  let K := height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) g p
  have hi := regularized_parallel_inverse_scaled Q hQ ρ hr hN hgp hpN hP
  change _ ≤ 484*(1+2*(N:ℝ))*((2:ℝ)^N)^(K+6*lam) at hi
  have hRp : 0 < (2:ℝ)^N := by positivity
  have he : ((2:ℝ)^N)^(1000*sig)*((2:ℝ)^N)^(K+6*lam) =
      ((2:ℝ)^N)^(K+1000*sig+6*lam) := by rw [← Real.rpow_add hRp]; congr 1; ring
  have hK : 0 ≤ K := height_nonneg _ hgp
  have hz : 1 ≤ ((2:ℝ)^N)^(K+1000*sig+6*lam) :=
    Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
  have hn : 1 ≤ 1+2*(N:ℝ) := by have := Nat.cast_nonneg (α := ℝ) N; linarith
  have hb := mul_le_mul_of_nonneg_left hi
    (by positivity : 0 ≤ 8*Real.pi*((2:ℝ)^N)^(1000*sig))
  have hid : 8*Real.pi*((2:ℝ)^N)^(1000*sig)*
      (484*(1+2*(N:ℝ))*((2:ℝ)^N)^(K+6*lam)) =
      3872*Real.pi*(1+2*(N:ℝ))*((2:ℝ)^N)^(K+1000*sig+6*lam) := by
    calc
      _ = 3872*Real.pi*(1+2*(N:ℝ))*
        (((2:ℝ)^N)^(1000*sig)*((2:ℝ)^N)^(K+6*lam)) := by ring
      _ = _ := by rw [he]
  rw [hid] at hb
  have hdiag : 2*Real.pi ≤ 2*Real.pi*(1+2*(N:ℝ))*((2:ℝ)^N)^(K+1000*sig+6*lam) := by
    calc
      _ ≤ 2*Real.pi*(1+2*(N:ℝ)) := le_mul_of_one_le_right (by positivity) hn
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hz
  change _ ≤ (3874*Real.pi)*(1+2*(N:ℝ))*((2:ℝ)^N)^(K+1000*sig+6*lam)
  calc
    _ = 2*Real.pi+8*Real.pi*((2:ℝ)^N)^(1000*sig)*
      ((∑ c ∈ (parallelTestCells Q ρ g p P).erase P,
        1/dist (Q.descendant c).center (Q.descendant P).center)/(2:ℝ)^p) := by ring
    _ ≤ _ := by linarith
theorem uniform_parallel_exceptional {lam sig : ℝ} (hlam : 0 < lam) (hsig : 0 < sig) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicSquare), Q.side = 1 →
      ∀ (ρ : Measure Plane) (m : ℝ → ℝ) (B : ℕ) (δ : ℝ),
      RegularizedProfileData Q ρ N B δ lam m →
      ∀ g p : ℕ, g ≤ p → p ≤ N → ∀ P : CellPath, P.length = p →
      sourceArcLength (parallelGoodSet Q ρ g p P
        (2/(2:ℝ)^p*((2:ℝ)^N)^(1000*sig))
        (((2:ℝ)^N)^(height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) g p+2000*(lam+sig))))ᶜ ≤
          ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig))) := by
  obtain ⟨N₁,hN₁⟩ := fixed_linear_subpower (3874*Real.pi) (by positivity) (add_pos hlam hsig)
  refine ⟨max 1 N₁,?_⟩
  intro N hN Q hQ ρ m B δ hr g p hgp hpN P hP
  have hNpos : 0 < N := by omega
  let K := height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) g p
  have hb := regularized_parallel_strip_sum Q hQ ρ hr hNpos hlam hsig hgp hpN hP
  apply (parallelGoodSet_compl_bound Q ρ g p P (by positivity) (by positivity)).trans
  apply (ENNReal.div_le_div_right hb _).trans
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hc := hN₁ N ((le_max_right _ _).trans hN)
  apply le_trans _ (angular_ratio_absorption (K := K) hlam hsig hc)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
  dsimp [K]; linarith
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem regularized_projection_card (Q : DyadicSquare) (hQ : Q.side = 1)
    (ρ : Measure Plane) {m : ℝ → ℝ} {N B : ℕ} {δ lam : ℝ}
    (hr : RegularizedProfileData Q ρ N B δ lam m)
    {p u : ℕ} (hpu : p ≤ u) (huN : u ≤ N) {P : CellPath} (hP : P.length = p) :
    ((projectionTestCells Q ρ p u P).card:ℝ) ≤
      64*((2:ℝ)^N)^(m u-m p+6*lam) := by
  have hc : ((projectionTestCells Q ρ p u P).card:ℝ) ≤
      ((occupiedCenterCells Q ρ u (Q.descendant P).center (3/(2:ℝ)^p)).card:ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (projection_cells_subset_ball Q hQ ρ p u hP))
  have hp := hr.packing p u hpu huN (Q.descendant P).center 3 (by norm_num)
  norm_num [hQ] at hp
  exact hc.trans hp
theorem regularized_projection_strip_sum (Q : DyadicSquare) (hQ : Q.side = 1)
    (ρ : Measure Plane) {m : ℝ → ℝ} {N B : ℕ} {δ lam sig : ℝ}
    (hr : RegularizedProfileData Q ρ N B δ lam m) (hN : 0 < N)
    (hlam : 0 < lam) (hsig : 0 < sig)
    {p u : ℕ} (hpu : p ≤ u) (huN : u ≤ N) {P : CellPath} (hP : P.length = p) :
    ∑ cc ∈ (projectionTestCells Q ρ p u P).product (projectionTestCells Q ρ p u P),
      stripHitBound (2/(2:ℝ)^u*((2:ℝ)^N)^(1000*sig))
        ((Q.descendant cc.1).center-(Q.descendant cc.2).center) ≤
      ENNReal.ofReal ((247936*Real.pi)*(1+2*(N:ℝ))*((2:ℝ)^N)^
        (m u-m p+height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) p u+1000*sig+12*lam)) := by
  apply (projection_strip_sum_rows Q hQ ρ p u hP _).trans
  let Z := (3874*Real.pi)*(1+2*(N:ℝ))*((2:ℝ)^N)^
    (height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) p u+1000*sig+6*lam)
  have hz : 0 ≤ Z := by dsimp [Z]; positivity
  have hh : (∑ a ∈ projectionTestCells Q ρ p u P,
      ∑ c ∈ parallelTestCells Q ρ p u a,
        stripHitBound (2/(2:ℝ)^u*((2:ℝ)^N)^(1000*sig))
          (quarterTurn ((Q.descendant c).center-(Q.descendant a).center))) ≤
      ∑ _a ∈ projectionTestCells Q ρ p u P, ENNReal.ofReal Z := by
    apply Finset.sum_le_sum
    intro a ha
    exact regularized_parallel_strip_sum Q hQ ρ hr hN hlam hsig hpu huN
      ((mem_dyadicPaths u a).mp (Finset.mem_filter.mp ha).1)
  apply hh.trans
  rw [Finset.sum_const, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hc := mul_le_mul_of_nonneg_right (regularized_projection_card Q hQ ρ hr hpu huN hP) hz
  apply hc.trans_eq
  dsimp [Z]
  have hRp : 0 < (2:ℝ)^N := by positivity
  calc
    _ = (247936*Real.pi)*(1+2*(N:ℝ))*
      (((2:ℝ)^N)^(m u-m p+6*lam)*((2:ℝ)^N)^
        (height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) p u+1000*sig+6*lam)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hRp]
      congr 2
      ring
theorem uniform_projection_exceptional {lam sig : ℝ} (hlam : 0 < lam) (hsig : 0 < sig) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicSquare), Q.side = 1 →
      ∀ (ρ : Measure Plane) (m : ℝ → ℝ) (B : ℕ) (δ : ℝ),
      RegularizedProfileData Q ρ N B δ lam m →
      ∀ p u : ℕ, p ≤ u → u ≤ N → ∀ P : CellPath, P.length = p →
      sourceArcLength (projectionGoodSet Q ρ p u P
        (2/(2:ℝ)^u*((2:ℝ)^N)^(1000*sig))
        (((2:ℝ)^N)^(m u-m p+height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) p u+2000*(lam+sig))))ᶜ ≤
          ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig))) := by
  obtain ⟨N₁,hN₁⟩ := fixed_linear_subpower (247936*Real.pi) (by positivity) (add_pos hlam hsig)
  refine ⟨max 1 N₁,?_⟩
  intro N hN Q hQ ρ m B δ hr p u hpu huN P hP
  have hb := regularized_projection_strip_sum Q hQ ρ hr (by omega) hlam hsig hpu huN hP
  apply (projectionGoodSet_compl_bound Q ρ p u P (by positivity) (by positivity)).trans
  apply (ENNReal.div_le_div_right hb _).trans
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact angular_ratio_absorption hlam hsig (hN₁ N ((le_max_right _ _).trans hN))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem actual_angular_regularization (Q : DyadicSquare) (hQ : Q.side = 1)
    (μ : Measure Plane) [IsProbabilityMeasure μ] (hcarry : μ Q.carrierᶜ = 0)
    {δ C lam sig : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam) (hsig : 0 < sig)
    (hball : ∀ x : Plane, ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C*r^(1+δ))) :
    ∃ H N₀ : ℕ, 0 < H ∧ (H:ℝ) ≤ 1/lam+2 ∧ ∀ N ≥ N₀,
      let B := N/H
      let t := ENNReal.ofReal (((2:ℝ)^N)^(-lam))
      let L := regularizationLeaves Q μ N
      let F := regularizationLabel Q μ N B
      (retainedClassLabels Q μ N B t).card ≤ (4*N+1)^(2*H+1) ∧
      μ (retainedClassUnion Q μ N B t)ᶜ ≤ ENNReal.ofReal (((2:ℝ)^N)^(-2:ℝ))+
        (((4*N+1)^(2*H+1):ℕ):ENNReal)*t ∧
      ∀ T ∈ retainedClassLabels Q μ N B t,
        t ≤ classMeasure Q μ L F T univ ∧
        ∃ m : ℝ → ℝ,
          RegularizedProfileData Q (normalizedClass Q μ L F T) N B δ lam m ∧
          SourceAngularBounds Q (normalizedClass Q μ L F T) m N lam sig := by
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  obtain ⟨H,N₁,hH,hHbound,hreg⟩ := actual_profile_regularization Q hside μ hcarry hC hlam hball
  obtain ⟨N₂,hpar⟩ := uniform_parallel_exceptional hlam hsig
  obtain ⟨N₃,hproj⟩ := uniform_projection_exceptional hlam hsig
  refine ⟨H,max N₁ (max N₂ N₃),hH,hHbound,?_⟩
  intro N hN
  have hNmax : max N₂ N₃ ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hc,hd,hr⟩ := hreg N ((le_max_left _ _).trans hN)
  refine ⟨hc,hd,?_⟩
  intro T hT
  obtain ⟨hmass,m,hm⟩ := hr T hT
  exact ⟨hmass,m,hm,⟨hpar N ((le_max_left _ _).trans hNmax) Q hQ _ m _ δ hm,
    hproj N ((le_max_right _ _).trans hNmax) Q hQ _ m _ δ hm⟩⟩
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
theorem sourceAngularWidth_zero (N : ℕ) (sig : ℝ) (J n : ℕ) :
    sourceAngularWidth N sig J 0 n = 2/(2:ℝ)^n*((2:ℝ)^N)^(1000*sig) := by
  simp [sourceAngularWidth]
theorem sourceAngularWidth_gap (N : ℕ) (sig : ℝ) {J : ℕ} (hJ : 0 < J) (i n : ℕ) :
    sourceAngularWidth N sig J i n-sourceAngularWidth N sig J (i+1) n =
      ((2:ℝ)^N)^(1000*sig)/((J:ℝ)*(2:ℝ)^n) := by
  have hj : (J:ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  simp only [sourceAngularWidth,Nat.cast_add,Nat.cast_one]
  field_simp
  ring
theorem uniform_angular_width_gap {sig : ℝ} (hsig : 0 < sig)
    {J : ℕ} (hJ : 0 < J) (C : ℝ) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ g n : ℕ, g ≤ n → ∀ i : ℕ,
      sourceAngularWidth N sig J (i+1) n+
        (C/(2:ℝ)^g)*sourceAngularRadius N sig (n-g) ≤
      sourceAngularWidth N sig J i n := by
  obtain ⟨N₀,hN₀⟩ := fixed_constant_absorbed (by positivity : 0 < 950*sig) (C*(J:ℝ))
  refine ⟨N₀,?_⟩
  intro N hN g n hgn i
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hRp : 0 < (2:ℝ)^N := by positivity
  have hconst := mul_le_mul_of_nonneg_right (hN₀ N hN)
    (by positivity : 0 ≤ ((2:ℝ)^N)^(50*sig))
  have he : ((2:ℝ)^N)^(950*sig)*((2:ℝ)^N)^(50*sig) =
      ((2:ℝ)^N)^(1000*sig) := by rw [← Real.rpow_add hRp]; congr 1; ring
  rw [he] at hconst
  have hp : (2:ℝ)^g*(2:ℝ)^(n-g) = (2:ℝ)^n := by rw [← pow_add,Nat.add_sub_of_le hgn]
  have hb : (C/(2:ℝ)^g)*sourceAngularRadius N sig (n-g) ≤
      ((2:ℝ)^N)^(1000*sig)/((J:ℝ)*(2:ℝ)^n) := by
    calc
      _ ≤ (C/(2:ℝ)^g)*(1/(2:ℝ)^(n-g)*((2:ℝ)^N)^(50*sig)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = (C*(J:ℝ)*((2:ℝ)^N)^(50*sig))/((J:ℝ)*(2:ℝ)^n) := by
        rw [← hp]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hconst (by positivity)
  rw [← sourceAngularWidth_gap N sig hJ i n] at hb
  linarith
theorem uniform_parallel_width_transfer {sig : ℝ} (hsig : 0 < sig)
    {J : ℕ} (hJ : 0 < J) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicSquare) (ρ : Measure Plane),
      ∀ g p : ℕ, g ≤ p → ∀ (P : CellPath) (i : ℕ) (ω ω' : Plane),
      dist ω ω' ≤ C₀*sourceAngularRadius N sig (p-g) →
      parallelTestCount Q ρ g p P (sourceAngularWidth N sig J (i+1) p) ω' ≤
      parallelTestCount Q ρ g p P (sourceAngularWidth N sig J i p) ω := by
  obtain ⟨N₀,hN₀⟩ := uniform_angular_width_gap hsig hJ (10*C₀) (by positivity)
  refine ⟨N₀,?_⟩
  intro N hN Q ρ g p hgp P i ω ω' hdist
  apply parallelTestCount_transfer Q ρ g p P hdist
  convert hN₀ N hN g p hgp i using 1 <;> (first | rfl | ring)
theorem uniform_projection_width_transfer {sig : ℝ} (hsig : 0 < sig)
    {J : ℕ} (hJ : 0 < J) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicSquare), Q.side = 1 → ∀ (ρ : Measure Plane),
      ∀ p u : ℕ, p ≤ u → ∀ P : CellPath, P.length = p → ∀ (i : ℕ) (ω ω' : Plane),
      dist ω ω' ≤ C₀*sourceAngularRadius N sig (u-p) →
      projectionTestCount Q ρ p u P (sourceAngularWidth N sig J (i+1) u) ω' ≤
      projectionTestCount Q ρ p u P (sourceAngularWidth N sig J i u) ω := by
  obtain ⟨N₀,hN₀⟩ := uniform_angular_width_gap hsig hJ (2*C₀) (by positivity)
  refine ⟨N₀,?_⟩
  intro N hN Q hQ ρ p u hpu P hP i ω ω' hdist
  apply projectionTestCount_transfer Q (by rw [hQ]; norm_num) ρ p u hP hdist
  rw [hQ]
  convert hN₀ N hN p u hpu i using 1 <;> (first | rfl | ring)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory Function ContinuousLinearMap
open scoped Convolution Topology ContDiff
theorem thickenedIndicator_bounds (G : Set ℝ) (η x : ℝ) :
    0 ≤ thickenedIndicator G η x ∧ thickenedIndicator G η x ≤ 1 := by
  classical
  by_cases h : x ∈ thickening (2*η) G <;> simp [thickenedIndicator,h]
theorem thickenedIndicator_locallyIntegrable (G : Set ℝ) (η : ℝ) :
    LocallyIntegrable (thickenedIndicator G η) volume :=
  (continuous_const.locallyIntegrable (μ := volume)).indicator isOpen_thickening.measurableSet
theorem smoothAngleMask_contDiff (G : Set ℝ) (η : ℝ) (hη : 0 < η) :
    ContDiff ℝ ∞ (smoothAngleMask G η hη) :=
  (angleBump η hη).hasCompactSupport_normed.contDiff_convolution_left _
    (angleBump η hη).contDiff_normed (thickenedIndicator_locallyIntegrable G η)
theorem smoothAngleMask_bounds (G : Set ℝ) (η : ℝ) (hη : 0 < η) (x : ℝ) :
    0 ≤ smoothAngleMask G η hη x ∧ smoothAngleMask G η hη x ≤ 1 := by
  have hp := (angleBump η hη).nonneg_normed (μ := volume)
  constructor
  · apply integral_nonneg
    intro t
    exact mul_nonneg (hp t) (thickenedIndicator_bounds G η (x-t)).1
  · have he : (((angleBump η hη).normed volume) ⋆[lsmul ℝ ℝ,volume] (fun _ : ℝ => (1:ℝ))) x = 1 :=
      (angleBump η hη).normed_convolution_eq_right (fun _ _ => rfl)
    rw [← he]
    apply convolution_mono_right_of_nonneg _ hp (fun t => (thickenedIndicator_bounds G η t).2) (fun _ => zero_le_one)
    simpa only [ConvolutionExistsAt,lsmul_apply,smul_eq_mul,mul_one] using
      (angleBump η hη).integrable_normed (μ := volume)
theorem smoothAngleMask_eq_one (G : Set ℝ) (η : ℝ) (hη : 0 < η) {x : ℝ} (hx : x ∈ G) :
    smoothAngleMask G η hη x = 1 := by
  have hi : thickenedIndicator G η x = 1 := by
    apply Set.indicator_of_mem
    exact mem_thickening_iff.mpr ⟨x,hx,by simpa using mul_pos (by norm_num : (0:ℝ)<2) hη⟩
  rw [smoothAngleMask,← hi]
  apply ContDiffBump.normed_convolution_eq_right
  intro y hy
  rw [hi]
  apply Set.indicator_of_mem
  apply mem_thickening_iff.mpr
  refine ⟨x,hx,?_⟩
  change dist y x < η at hy
  linarith
theorem smoothAngleMask_support (G : Set ℝ) (η : ℝ) (hη : 0 < η) :
    Function.support (smoothAngleMask G η hη) ⊆ thickening (3*η) G := by
  intro x hx
  obtain ⟨a,ha,b,hb,hab⟩ := support_convolution_subset (lsmul ℝ ℝ) hx
  rw [(angleBump η hη).support_normed_eq] at ha
  have hb' : b ∈ thickening (2*η) G := by
    by_contra hn
    exact hb (Set.indicator_of_notMem hn (fun _ : ℝ => (1:ℝ)))
  obtain ⟨z,hz,hbz⟩ := mem_thickening_iff.mp hb'
  apply mem_thickening_iff.mpr
  refine ⟨z,hz,?_⟩
  change dist a 0 < η at ha
  rw [← hab]
  have he : dist (a+b) b = dist a 0 := by simp [dist_eq_norm]
  have hd := dist_triangle (a+b) b z
  rw [he] at hd
  linarith
theorem smoothAngleMask_tsupport (G : Set ℝ) (η : ℝ) (hη : 0 < η) :
    tsupport (smoothAngleMask G η hη) ⊆ thickening (4*η) G := by
  exact (closure_mono (smoothAngleMask_support G η hη)).trans
    ((closure_thickening_subset_cthickening (3*η) G).trans
      (cthickening_subset_thickening' (by positivity) (by linarith) G))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory Function ContinuousLinearMap
open scoped Convolution Topology ContDiff
theorem thickening_periodic {G : Set ℝ} {T : ℝ}
    (hG : ∀ x : ℝ, x+T ∈ G ↔ x ∈ G) (r x : ℝ) :
    x+T ∈ thickening r G ↔ x ∈ thickening r G := by
  constructor
  · intro hx
    obtain ⟨z,hz,hd⟩ := mem_thickening_iff.mp hx
    refine mem_thickening_iff.mpr ⟨z-T,?_,?_⟩
    · exact (hG (z-T)).mp (by simpa using hz)
    · simpa only [Real.dist_eq] using (show |x-(z-T)| < r by
        convert hd using 1; simp only [Real.dist_eq]; congr 1; ring)
  · intro hx
    obtain ⟨z,hz,hd⟩ := mem_thickening_iff.mp hx
    exact mem_thickening_iff.mpr ⟨z+T,(hG z).mpr hz,by simpa using hd⟩
theorem thickenedIndicator_periodic {G : Set ℝ} {T : ℝ}
    (hG : ∀ x : ℝ, x+T ∈ G ↔ x ∈ G) (η : ℝ) :
    Function.Periodic (thickenedIndicator G η) T := by
  intro x
  classical
  simp only [thickenedIndicator,Set.indicator_apply,thickening_periodic hG]
theorem smoothAngleMask_periodic {G : Set ℝ} {T : ℝ}
    (hG : ∀ x : ℝ, x+T ∈ G ↔ x ∈ G) (η : ℝ) (hη : 0 < η) :
    Function.Periodic (smoothAngleMask G η hη) T := by
  intro x
  unfold smoothAngleMask
  simp only [convolution_def]
  apply integral_congr_ae
  filter_upwards [] with t
  have hp := thickenedIndicator_periodic hG η (x-t)
  rw [show x+T-t = (x-t)+T by ring,hp]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory Function
open scoped ContDiff Topology
theorem angleBump_scale (η : ℝ) (hη : 0 < η) (x : ℝ) :
    angleBump η hη x = angleBump 1 zero_lt_one (η⁻¹*x) := by
  rw [ContDiffBump.apply,ContDiffBump.apply]
  simp only [angleBump,smul_eq_mul,sub_zero]
  congr 1 <;> field_simp
theorem angleBump_integral_scale (η : ℝ) (hη : 0 < η) :
    (∫ x : ℝ, angleBump η hη x) = η*(∫ x : ℝ, angleBump 1 zero_lt_one x) := by
  simp_rw [angleBump_scale η hη]
  rw [Measure.integral_comp_mul_left]
  simp [abs_of_pos hη,smul_eq_mul]
theorem angleBump_normed_scale (η : ℝ) (hη : 0 < η) (x : ℝ) :
    (angleBump η hη).normed volume x =
      η⁻¹*(angleBump 1 zero_lt_one).normed volume (η⁻¹*x) := by
  rw [ContDiffBump.normed_def,angleBump_scale,angleBump_integral_scale,ContDiffBump.normed_def]
  ring
theorem angleBump_normed_iteratedDeriv (η : ℝ) (hη : 0 < η) (j : ℕ) (x : ℝ) :
    iteratedDeriv j ((angleBump η hη).normed volume) x =
      η⁻¹*(η⁻¹)^j*iteratedDeriv j ((angleBump 1 zero_lt_one).normed volume) (η⁻¹*x) := by
  have he : (angleBump η hη).normed volume = fun x =>
      η⁻¹*(angleBump 1 zero_lt_one).normed volume (η⁻¹*x) := funext (angleBump_normed_scale η hη)
  rw [he,iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul (angleBump 1 zero_lt_one).contDiff_normed]
  ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory Function ContinuousLinearMap
open scoped Convolution Topology ContDiff
theorem compactSupport_iteratedDeriv {f : ℝ → ℝ} (hf : HasCompactSupport f) (j : ℕ) :
    HasCompactSupport (iteratedDeriv j f) := by
  induction j with
  | zero => simpa using hf
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
theorem iteratedDeriv_convolution_left {f g : ℝ → ℝ}
    (hfc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) (hg : LocallyIntegrable g volume)
    (j : ℕ) :
    iteratedDeriv j (f ⋆[lsmul ℝ ℝ,volume] g) =
      iteratedDeriv j f ⋆[lsmul ℝ ℝ,volume] g := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    have hd : ContDiff ℝ 1 (iteratedDeriv j f) :=
      (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp
        (hf.of_le (by exact_mod_cast (le_top : (j+1:ℕ∞) ≤ ⊤)) : ContDiff ℝ (j+1:ℕ) f)).2
    funext x
    simpa only [iteratedDeriv_succ] using
      ((compactSupport_iteratedDeriv hfc j).hasDerivAt_convolution_left
        (lsmul ℝ ℝ) hd hg x).deriv
theorem angleDerivativeConstant_nonneg (j : ℕ) : 0 ≤ angleDerivativeConstant j :=
  integral_nonneg (fun _ => norm_nonneg _)
theorem angleBump_derivative_L1 (η : ℝ) (hη : 0 < η) (j : ℕ) :
    (∫ x : ℝ, ‖iteratedDeriv j ((angleBump η hη).normed volume) x‖) =
      (η⁻¹)^j*angleDerivativeConstant j := by
  simp_rw [angleBump_normed_iteratedDeriv η hη j,norm_mul,Real.norm_eq_abs,abs_pow,
    abs_inv,abs_of_pos hη]
  rw [integral_const_mul,Measure.integral_comp_inv_mul_left
    (fun y : ℝ => |iteratedDeriv j ((angleBump 1 zero_lt_one).normed volume) y|) η]
  simp only [abs_of_pos hη,smul_eq_mul,angleDerivativeConstant,Real.norm_eq_abs]
  field_simp
theorem smoothAngleMask_derivative_bound (G : Set ℝ) (η : ℝ) (hη : 0 < η) (j : ℕ) (x : ℝ) :
    ‖iteratedDeriv j (smoothAngleMask G η hη) x‖ ≤
      (η⁻¹)^j*angleDerivativeConstant j := by
  rw [smoothAngleMask,iteratedDeriv_convolution_left
    (angleBump η hη).hasCompactSupport_normed (angleBump η hη).contDiff_normed
    (thickenedIndicator_locallyIntegrable G η),← angleBump_derivative_L1 η hη j]
  apply norm_integral_le_of_norm_le
  · exact (ContDiff.continuous_iteratedDeriv' j (angleBump η hη).contDiff_normed).integrable_of_hasCompactSupport
      (compactSupport_iteratedDeriv (angleBump η hη).hasCompactSupport_normed j) |>.norm
  · filter_upwards [] with t
    simp only [lsmul_apply,smul_eq_mul,norm_mul]
    have hb := thickenedIndicator_bounds G η (x-t)
    simp only [Real.norm_eq_abs,abs_of_nonneg hb.1]
    exact (mul_le_mul_of_nonneg_left hb.2 (abs_nonneg _)).trans_eq (mul_one _)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ContDiff Topology
theorem sourceTestMask_contDiff (G : Set UnitCircle) (d : ℝ) (hd : 0 < d) :
    ContDiff ℝ ∞ (sourceTestMask G d hd) := smoothAngleMask_contDiff _ _ _
theorem sourceTestMask_bounds (G : Set UnitCircle) (d : ℝ) (hd : 0 < d) (θ : ℝ) :
    0 ≤ sourceTestMask G d hd θ ∧ sourceTestMask G d hd θ ≤ 1 := smoothAngleMask_bounds _ _ _ _
theorem sourceTestMask_eq_one (G : Set UnitCircle) (d : ℝ) (hd : 0 < d)
    {θ : ℝ} (hθ : sourceUnitDirection θ ∈ G) : sourceTestMask G d hd θ = 1 :=
  smoothAngleMask_eq_one _ _ _ hθ
theorem sourceTestMask_derivatives (G : Set UnitCircle) (d : ℝ) (hd : 0 < d) (j : ℕ) (θ : ℝ) :
    ‖iteratedDeriv j (sourceTestMask G d hd) θ‖ ≤
      ((100:ℝ)^j*angleDerivativeConstant j)*(d⁻¹)^j := by
  apply (smoothAngleMask_derivative_bound _ _ _ _ _).trans_eq
  rw [inv_div,div_eq_mul_inv,mul_pow]
  ring
theorem sourceTestMask_support_transfer {G H : Set UnitCircle} {d : ℝ} (hd : 0 < d)
    (htransfer : ∀ (dir : UnitCircle), dir ∈ G → ∀ dir' : UnitCircle, dist (dir:Plane) (dir':Plane) ≤ d → dir' ∈ H) :
    tsupport (sourceTestMask G d hd) ⊆ sourceUnitDirection ⁻¹' H := by
  intro θ hθ
  obtain ⟨φ,hφ,hclose⟩ := mem_thickening_iff.mp (smoothAngleMask_tsupport _ _ _ hθ)
  apply htransfer (sourceUnitDirection φ) hφ (sourceUnitDirection θ)
  change dist (sourceDirection φ) (sourceDirection θ) ≤ d
  have hh := sourceDirection_dist_le φ θ
  rw [dist_comm θ φ] at hclose
  exact hh.trans (by linarith only [hclose, hd])
theorem uniform_parallel_mask_support {sig : ℝ} (hsig : 0 < sig) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicSquare) (ρ : Measure Plane),
      ∀ g p : ℕ, g ≤ p → ∀ (P : CellPath) (i : ℕ) (T : ℝ),
      tsupport (sourceParallelMask N sig J i Q ρ g p P T) ⊆
        sourceUnitDirection ⁻¹' parallelGoodSet Q ρ g p P (sourceAngularWidth N sig J (i+1) p) T := by
  obtain ⟨N₀,hN₀⟩ := uniform_parallel_width_transfer hsig hJ (C₀ := 1) zero_le_one
  refine ⟨N₀,?_⟩
  intro N hN Q ρ g p hgp P i T
  apply sourceTestMask_support_transfer
  intro dir hdir dir' hdist
  change (parallelTestCount Q ρ g p P (sourceAngularWidth N sig J (i+1) p) (dir':Plane):ℝ) ≤ T
  exact (Nat.cast_le.mpr (hN₀ N hN Q ρ g p hgp P i dir dir' (by simpa using hdist))).trans hdir
theorem uniform_projection_mask_support {sig : ℝ} (hsig : 0 < sig) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicSquare), Q.side = 1 → ∀ (ρ : Measure Plane),
      ∀ p u : ℕ, p ≤ u → ∀ P : CellPath, P.length = p → ∀ (i : ℕ) (T : ℝ),
      tsupport (sourceProjectionMask N sig J i Q ρ p u P T) ⊆
        sourceUnitDirection ⁻¹' projectionGoodSet Q ρ p u P (sourceAngularWidth N sig J (i+1) u) T := by
  obtain ⟨N₀,hN₀⟩ := uniform_projection_width_transfer hsig hJ (C₀ := 1) zero_le_one
  refine ⟨N₀,?_⟩
  intro N hN Q hQ ρ p u hpu P hP i T
  apply sourceTestMask_support_transfer
  intro dir hdir dir' hdist
  change (projectionTestCount Q ρ p u P (sourceAngularWidth N sig J (i+1) u) (dir':Plane):ℝ) ≤ T
  exact (Nat.cast_le.mpr (hN₀ N hN Q hQ ρ p u hpu P hP i dir dir' (by simpa using hdist))).trans hdir
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ContDiff Topology
theorem measurable_sourceAngle : Measurable sourceAngle := by
  unfold sourceAngle
  exact Complex.measurable_arg.comp
    (Complex.orthonormalBasisOneI.repr.symm.continuous.measurable.comp continuous_subtype_val.measurable)
theorem sourceTestMask_periodic (G : Set UnitCircle) (d : ℝ) (hd : 0 < d) :
    Function.Periodic (sourceTestMask G d hd) (2*Real.pi) := by
  apply smoothAngleMask_periodic
  intro θ
  have he : sourceUnitDirection (θ+2*Real.pi) = sourceUnitDirection θ := by
    apply Subtype.ext
    simp only [sourceUnitDirection,sourceDirection,Real.cos_add_two_pi,Real.sin_add_two_pi]
  simp only [mem_preimage,he]
theorem measurable_circleTestMask (G : Set UnitCircle) (d : ℝ) (hd : 0 < d) :
    Measurable (circleTestMask G d hd) :=
  (sourceTestMask_contDiff G d hd).continuous.measurable.comp measurable_sourceAngle
theorem circleTestMask_bounds (G : Set UnitCircle) (d : ℝ) (hd : 0 < d) (dir : UnitCircle) :
    0 ≤ circleTestMask G d hd dir ∧ circleTestMask G d hd dir ≤ 1 := sourceTestMask_bounds _ _ _ _
theorem circleTestMask_eq_one (G : Set UnitCircle) (d : ℝ) (hd : 0 < d)
    {dir : UnitCircle} (hdir : dir ∈ G) : circleTestMask G d hd dir = 1 := by
  apply sourceTestMask_eq_one
  simpa only [sourceUnitDirection_sourceAngle] using hdir
theorem circleTestMask_comp (G : Set UnitCircle) (d : ℝ) (hd : 0 < d) (θ : ℝ) :
    circleTestMask G d hd (sourceUnitDirection θ) = sourceTestMask G d hd θ := by
  unfold circleTestMask
  rw [sourceAngle_sourceUnitDirection]
  have he := Complex.arg_cos_add_sin_mul_I_sub θ
  simp only [← Complex.ofReal_cos,← Complex.ofReal_sin] at he
  rw [sub_eq_iff_eq_add] at he
  rw [he]
  have hp := (sourceTestMask_periodic G d hd).int_mul ⌊(Real.pi-θ)/(2*Real.pi)⌋
  simpa only [mul_comm,add_comm] using hp θ
theorem circleTestMask_angular_contDiff (G : Set UnitCircle) (d : ℝ) (hd : 0 < d) :
    ContDiff ℝ ∞ (fun θ => circleTestMask G d hd (sourceUnitDirection θ)) := by
  simpa only [circleTestMask_comp] using sourceTestMask_contDiff G d hd
theorem circleTestMask_failure_le (G : Set UnitCircle) (hG : MeasurableSet G)
    (d : ℝ) (hd : 0 < d) :
    sourceArcLength {dir | circleTestMask G d hd dir ≠ 1} ≤ sourceArcLength Gᶜ := by
  rw [measure_eq_iInf {dir | circleTestMask G d hd dir ≠ 1}]
  refine iInf_le_of_le Gᶜ (iInf_le_of_le ?_ (iInf_le_of_le hG.compl le_rfl))
  intro dir hdir hmem
  exact hdir (circleTestMask_eq_one G d hd hmem)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ContDiff Topology
theorem circleTestMask_antipodal {G : Set UnitCircle}
    (hG : ∀ dir : UnitCircle, circleAntipode dir ∈ G ↔ dir ∈ G)
    (d : ℝ) (hd : 0 < d) (dir : UnitCircle) :
    circleTestMask G d hd (circleAntipode dir) = circleTestMask G d hd dir := by
  have hp : Function.Periodic (sourceTestMask G d hd) Real.pi := by
    apply smoothAngleMask_periodic
    intro θ
    simpa only [mem_preimage,sourceUnitDirection_add_pi] using hG (sourceUnitDirection θ)
  rw [← sourceUnitDirection_sourceAngle dir,← sourceUnitDirection_add_pi,
    circleTestMask_comp,circleTestMask_comp,hp]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ContDiff Topology
theorem spatialAnchorMask_eq (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (n : ℕ)
    (G : CellPath → Set UnitCircle) (d : ℝ) (hd : 0 < d) {P : CellPath}
    (hP : P ∈ occupiedAnchorPaths Q ρ n) {x : Plane} (hx : x ∈ (Q.descendant P).carrier)
    (dir : UnitCircle) : spatialAnchorMask Q ρ n G d hd x dir = circleTestMask (G P) d hd dir := by
  classical
  unfold spatialAnchorMask
  rw [Finset.sum_eq_single P]
  · simp [hx]
  · intro c hc hcP
    have hdj := Q.descendants_disjoint hQ
      (((mem_dyadicPaths n c).mp (Finset.mem_filter.mp hc).1).trans
        ((mem_dyadicPaths n P).mp (Finset.mem_filter.mp hP).1).symm) hcP
    have hx' : x ∉ (Q.descendant c).carrier := fun h => Set.disjoint_left.mp hdj h hx
    simp [hx']
  · intro h; exact (h hP).elim
theorem spatialAnchorMask_zero (Q : DyadicSquare) (ρ : Measure Plane) (n : ℕ)
    (G : CellPath → Set UnitCircle) (d : ℝ) (hd : 0 < d) {x : Plane}
    (hx : ∀ P ∈ occupiedAnchorPaths Q ρ n, x ∉ (Q.descendant P).carrier) (dir : UnitCircle) :
    spatialAnchorMask Q ρ n G d hd x dir = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro P hP
  simp [hx P hP]
theorem spatialAnchorMask_bounds (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (n : ℕ)
    (G : CellPath → Set UnitCircle) (d : ℝ) (hd : 0 < d) (x : Plane) (dir : UnitCircle) :
    0 ≤ spatialAnchorMask Q ρ n G d hd x dir ∧ spatialAnchorMask Q ρ n G d hd x dir ≤ 1 := by
  by_cases hx : ∃ P ∈ occupiedAnchorPaths Q ρ n, x ∈ (Q.descendant P).carrier
  · obtain ⟨P,hP,hx⟩ := hx
    rw [spatialAnchorMask_eq Q hQ ρ n G d hd hP hx]
    exact circleTestMask_bounds _ _ _ _
  · push Not at hx
    rw [spatialAnchorMask_zero Q ρ n G d hd hx]
    norm_num
theorem measurable_spatialAnchorMask (Q : DyadicSquare) (ρ : Measure Plane) (n : ℕ)
    (G : CellPath → Set UnitCircle) (d : ℝ) (hd : 0 < d) :
    Measurable (fun z : Plane × UnitCircle => spatialAnchorMask Q ρ n G d hd z.1 z.2) := by
  classical
  apply Finset.measurable_sum
  intro P _
  exact Measurable.ite ((Q.descendant P).measurable.preimage measurable_fst)
    ((measurable_circleTestMask _ _ _).comp measurable_snd) measurable_const
theorem spatialAnchorMask_contDiff (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (n : ℕ)
    (G : CellPath → Set UnitCircle) (d : ℝ) (hd : 0 < d) (x : Plane) :
    ContDiff ℝ ∞ (fun θ => spatialAnchorMask Q ρ n G d hd x (sourceUnitDirection θ)) := by
  by_cases hx : ∃ P ∈ occupiedAnchorPaths Q ρ n, x ∈ (Q.descendant P).carrier
  · obtain ⟨P,hP,hx⟩ := hx
    simpa only [spatialAnchorMask_eq Q hQ ρ n G d hd hP hx] using circleTestMask_angular_contDiff (G P) d hd
  · push Not at hx
    simp only [spatialAnchorMask_zero Q ρ n G d hd hx]
    exact contDiff_const
theorem ae_occupied_anchor (Q : DyadicSquare) (ρ : Measure Plane) (hcarry : ρ Q.carrierᶜ = 0) (n : ℕ) :
    ∀ᵐ x ∂ρ, ∃ P ∈ occupiedAnchorPaths Q ρ n, x ∈ (Q.descendant P).carrier := by
  have hroot : ∀ᵐ x ∂ρ, x ∈ Q.carrier := ae_iff.mpr hcarry
  have hz : ∀ᵐ x ∂ρ, ∀ P : CellPath, ρ (Q.descendant P).carrier = 0 → x ∉ (Q.descendant P).carrier := by
    apply ae_all_iff.mpr
    intro P
    by_cases h : ρ (Q.descendant P).carrier = 0
    · filter_upwards [show ∀ᵐ x ∂ρ, x ∉ (Q.descendant P).carrier from by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using h] with x hx
      exact fun _ => hx
    · exact Filter.Eventually.of_forall (fun _ h' => (h h').elim)
  filter_upwards [hroot,hz] with x hx hzero
  obtain ⟨P,hP,hx⟩ := Q.mem_descendant_at_depth n hx
  refine ⟨P,Finset.mem_filter.mpr ⟨hP,?_⟩,hx⟩
  exact bot_lt_iff_ne_bot.mpr (fun he => hzero P he hx)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
theorem policy_right_block {N q a t : ℕ} (hq : 0 < q) (ht : t ≤ N) (hwide : a+100*q < t) :
    ∃ k ∈ policyBlocks N q a t, t-2*q ≤ (k+1)*q-1 := by
  let j := (t-q+1)/q
  have hj : 0 < j := Nat.div_pos (by omega) hq
  have hlo := Nat.div_mul_le_self (t-q+1) q
  have hhi := Nat.lt_mul_div_succ (t-q+1) hq
  change j*q ≤ t-q+1 at hlo
  rw [Nat.mul_comm q] at hhi
  change t-q+1 < (j+1)*q at hhi
  have hmul : (j+1)*q = j*q+q := by ring
  have he : (j-1+1)*q = j*q := by rw [Nat.sub_add_cancel hj]
  have he' : (j-1)*q+q = j*q := by simpa only [Nat.add_mul,one_mul] using he
  have hleft : a+q ≤ (j-1)*q := by omega
  have hkn : (j-1)*q ≤ N := by omega
  refine ⟨j-1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,hleft,by omega⟩,by omega⟩
  exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hq).mpr hkn)
theorem policyDepth_minimizes (A : ℕ → ℝ) {N q a t n : ℕ} (hq : 0 < q)
    (hne : (policyBlocks N q a t).Nonempty) (hn : n ≤ N)
    (hblock : n/q ∈ policyBlocks N q a t) : A (policyDepth A N q a t) ≤ A n := by
  have hkey := finiteArgmin_spec hne (fun k => A (policyRepresentative A N q k))
  have hcell : n ∈ policyBlock N q (n/q) := by
    apply Finset.mem_Ico.mpr
    have hlo := Nat.div_mul_le_self n q
    have hhi := Nat.lt_mul_div_succ n hq
    rw [Nat.mul_comm q] at hhi
    exact ⟨hlo,lt_min hhi (Nat.lt_succ_of_le hn)⟩
  exact (hkey.2 _ hblock).trans
    ((policyRepresentative_spec A hq ((Nat.div_mul_le_self n q).trans hn)).2.2.2 n hcell)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
theorem policy_blocks_order_convex {N q a t j k l : ℕ}
    (hj : j ∈ policyBlocks N q a t) (hl : l ∈ policyBlocks N q a t)
    (hjk : j ≤ k) (hkl : k ≤ l) : k ∈ policyBlocks N q a t := by
  have hj' := policyBlocks_mem hj
  have hl' := policyBlocks_mem hl
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_,?_⟩
  · exact hj'.2.1.trans (Nat.mul_le_mul_right q hjk)
  · exact (Nat.mul_le_mul_right q (Nat.add_le_add_right hkl 1)).trans hl'.2.2
theorem policy_interior_interval (A : ℕ → ℝ) {N q a t : ℕ} (hq : 0 < q)
    (ht : t ≤ N) (hwide : a+100*q < t) :
    ∃ l u : ℕ, l ≤ a+2*q ∧ t ≤ u+2*q ∧
      l ≤ policyDepth A N q a t ∧ policyDepth A N q a t ≤ u ∧
      ∀ n, l ≤ n → n ≤ u → A (policyDepth A N q a t) ≤ A n := by
  let S := policyBlocks N q a t
  have hS : S.Nonempty := policyBlocks_nonempty hq ht hwide
  let j := S.min' hS
  let k := S.max' hS
  have hj : j ∈ S := S.min'_mem hS
  have hk : k ∈ S := S.max'_mem hS
  have hj' := policyBlocks_mem hj
  have hk' := policyBlocks_mem hk
  have hkpos : 0 < (k+1)*q := Nat.mul_pos (by omega) hq
  have huN : (k+1)*q-1 ≤ N := by omega
  obtain ⟨j₀,hj₀,hleft⟩ := policy_left_block hq ht hwide
  obtain ⟨k₀,hk₀,hright⟩ := policy_right_block hq ht hwide
  have hjj₀ : j ≤ j₀ := S.min'_le j₀ hj₀
  have hk₀k : k₀ ≤ k := S.le_max' k₀ hk₀
  have hlower : j*q ≤ a+2*q := (Nat.mul_le_mul_right q hjj₀).trans hleft
  have hupper : t ≤ ((k+1)*q-1)+2*q := by
    have hh := Nat.mul_le_mul_right q (Nat.add_le_add_right hk₀k 1)
    omega
  let key := policyKey A N q a t
  have hkey : key ∈ S := (finiteArgmin_spec hS (fun j => A (policyRepresentative A N q j))).1
  have hkeylo : j ≤ key := S.min'_le key hkey
  have hkeyhi : key ≤ k := S.le_max' key hkey
  have hrep := policyRepresentative_spec A hq
    ((Nat.le_div_iff_mul_le hq).mp (policyBlocks_mem hkey).1)
  have hplo : j*q ≤ policyDepth A N q a t := (Nat.mul_le_mul_right q hkeylo).trans hrep.1
  have hphi : policyDepth A N q a t ≤ (k+1)*q-1 := by
    have hh := hrep.2.1.trans_le (Nat.mul_le_mul_right q (Nat.add_le_add_right hkeyhi 1))
    exact Nat.le_sub_one_of_lt hh
  refine ⟨j*q,(k+1)*q-1,hlower,hupper,hplo,hphi,?_⟩
  intro n hnlo hnhi
  have hnN : n ≤ N := hnhi.trans huN
  have hjn : j ≤ n/q := (Nat.le_div_iff_mul_le hq).mpr hnlo
  have hnk : n/q ≤ k := by
    have hh : n < (k+1)*q := by omega
    have hd := (Nat.div_lt_iff_lt_mul hq).mpr hh
    omega
  exact policyDepth_minimizes A hq hS hnN (policy_blocks_order_convex hj hk hjn hnk)
theorem policy_representatives_card (A : ℕ → ℝ) (N q : ℕ) :
    (policyRepresentatives A N q).card ≤ N/q+1 :=
  Finset.card_image_le.trans (by simp)
theorem policyDepth_mem_representatives (A : ℕ → ℝ) {N q a t : ℕ}
    (hne : (policyBlocks N q a t).Nonempty) :
    policyDepth A N q a t ∈ policyRepresentatives A N q := by
  have hk := (finiteArgmin_spec hne (fun k => A (policyRepresentative A N q k))).1
  exact Finset.mem_image.mpr ⟨policyKey A N q a t,(Finset.mem_filter.mp hk).1,rfl⟩
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
theorem policyDescriptor_anchor_mem (A : ℕ → ℝ) {N q a t : ℕ} (hq : 0 < q)
    {d : PolicyDescriptor} (hd : d ∈ policyDescriptorList A N q a t) :
    descriptorAnchor d ∈ policyRepresentatives A N q := by
  obtain ⟨z,hz,hd⟩ := Finset.mem_biUnion.mp hd
  obtain ⟨hz,_,_,hwide⟩ := Finset.mem_filter.mp hz
  have huN : z.2 ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hz).2)
  rw [originDescriptor_anchor A hd]
  exact policyDepth_mem_representatives A (policyBlocks_nonempty hq huN hwide)
theorem policyDescriptor_origin (A : ℕ → ℝ) {N q a t : ℕ} (hq : 0 < q)
    {d : PolicyDescriptor} (hd : d ∈ policyDescriptorList A N q a t) :
    ∃ b u : ℕ, a ≤ b ∧ u ≤ t ∧ b+100*q < u ∧
      descriptorAnchor d = policyDepth A N q b u ∧ 0 < descriptorLength d ∧
      b ≤ descriptorAnchor d-descriptorLength d ∧ descriptorAnchor d+descriptorLength d ≤ u := by
  obtain ⟨z,hz,hd⟩ := Finset.mem_biUnion.mp hd
  obtain ⟨hz,hb,hu,hwide⟩ := Finset.mem_filter.mp hz
  have huN : z.2 ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hz).2)
  exact ⟨z.1,z.2,hb,hu,hwide,originDescriptor_anchor A hd,
    originDescriptor_length A hq huN hwide hd⟩
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ContDiff Topology
theorem measurable_descriptorGoodSet (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (P : CellPath) (b : PolicyDescriptor) :
    MeasurableSet (descriptorGoodSet Q ρ m N lam sig J i P b) := by
  cases b with
  | parallel g p => exact measurable_parallelGoodSet _ _ _ _ _ _ _
  | projection p u => exact measurable_projectionGoodSet _ _ _ _ _ _ _
theorem descriptorSpatialMask_bounds (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (b : PolicyDescriptor) (x : Plane) (dir : UnitCircle) :
    0 ≤ descriptorSpatialMask Q ρ m N lam sig J i b x dir ∧
      descriptorSpatialMask Q ρ m N lam sig J i b x dir ≤ 1 := spatialAnchorMask_bounds Q hQ _ _ _ _ _ _ _
theorem measurable_descriptorSpatialMask (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (b : PolicyDescriptor) :
    Measurable (fun z : Plane × UnitCircle => descriptorSpatialMask Q ρ m N lam sig J i b z.1 z.2) :=
  measurable_spatialAnchorMask _ _ _ _ _ _
theorem measurable_descriptorListMask (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (S : Finset PolicyDescriptor) :
    Measurable (fun z : Plane × UnitCircle => descriptorListMask Q ρ m N lam sig J i S z.1 z.2) := by
  apply Finset.measurable_prod
  intro b _
  exact measurable_descriptorSpatialMask _ _ _ _ _ _ _ _ _
theorem descriptorListMask_bounds (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (S : Finset PolicyDescriptor) (x : Plane) (dir : UnitCircle) :
    0 ≤ descriptorListMask Q ρ m N lam sig J i S x dir ∧
      descriptorListMask Q ρ m N lam sig J i S x dir ≤ 1 := by
  constructor
  · exact Finset.prod_nonneg (fun b _ => (descriptorSpatialMask_bounds Q hQ ρ m N lam sig J i b x dir).1)
  · exact Finset.prod_le_one (fun b _ => (descriptorSpatialMask_bounds Q hQ ρ m N lam sig J i b x dir).1)
      (fun b _ => (descriptorSpatialMask_bounds Q hQ ρ m N lam sig J i b x dir).2)
theorem descriptorGoodSet_exceptional (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J : ℕ)
    (ha : SourceAngularBounds Q ρ m N lam sig) {b : PolicyDescriptor} (hb : ValidDescriptor N b)
    {P : CellPath} (hP : P.length = descriptorAnchor b) :
    sourceArcLength (descriptorGoodSet Q ρ m N lam sig J 0 P b)ᶜ ≤
      ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig))) := by
  cases b with
  | parallel g p => simpa only [descriptorGoodSet,sourceAngularWidth_zero] using ha.parallel g p hb.1 hb.2 P hP
  | projection p u => simpa only [descriptorGoodSet,sourceAngularWidth_zero] using ha.projection p u hb.1 hb.2 P hP
theorem policyDescriptor_valid (A : ℕ → ℝ) {N q a t : ℕ} (hq : 0 < q) (ht : t ≤ N)
    {b : PolicyDescriptor} (hb : b ∈ policyDescriptorList A N q a t) : ValidDescriptor N b := by
  obtain ⟨s,u,_,hut,_,_,hpos,_,hbound⟩ := policyDescriptor_origin A hq hb
  cases b <;> simp only [descriptorLength,descriptorAnchor,ValidDescriptor] at hpos hbound ⊢ <;> omega
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ContDiff Topology
theorem descriptorGoodSet_antipodal (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (P : CellPath) (b : PolicyDescriptor) (dir : UnitCircle) :
    circleAntipode dir ∈ descriptorGoodSet Q ρ m N lam sig J i P b ↔
      dir ∈ descriptorGoodSet Q ρ m N lam sig J i P b := by
  cases b with
  | parallel g p =>
    change (parallelTestCount Q ρ g p P _ (-(dir:Plane)):ℝ) ≤ _ ↔ _
    rw [parallelTestCount_neg]
    rfl
  | projection p u =>
    change (projectionTestCount Q ρ p u P _ (-(dir:Plane)):ℝ) ≤ _ ↔ _
    rw [projectionTestCount_neg]
    rfl
theorem spatialAnchorMask_antipodal (Q : DyadicSquare) (ρ : Measure Plane) (n : ℕ)
    (G : CellPath → Set UnitCircle) (d : ℝ) (hd : 0 < d)
    (hG : ∀ P : CellPath, ∀ dir : UnitCircle, circleAntipode dir ∈ G P ↔ dir ∈ G P)
    (x : Plane) (dir : UnitCircle) :
    spatialAnchorMask Q ρ n G d hd x (circleAntipode dir) = spatialAnchorMask Q ρ n G d hd x dir := by
  classical
  unfold spatialAnchorMask
  apply Finset.sum_congr rfl
  intro P _
  rw [circleTestMask_antipodal (hG P)]
theorem descriptorSpatialMask_antipodal (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (b : PolicyDescriptor) (x : Plane) (dir : UnitCircle) :
    descriptorSpatialMask Q ρ m N lam sig J i b x (circleAntipode dir) =
      descriptorSpatialMask Q ρ m N lam sig J i b x dir :=
  spatialAnchorMask_antipodal Q ρ _ _ _ _ (fun P dir => descriptorGoodSet_antipodal Q ρ m N lam sig J i P b dir) x dir
theorem descriptorListMask_antipodal (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (S : Finset PolicyDescriptor) (x : Plane) (dir : UnitCircle) :
    descriptorListMask Q ρ m N lam sig J i S x (circleAntipode dir) =
      descriptorListMask Q ρ m N lam sig J i S x dir := by
  unfold descriptorListMask
  apply Finset.prod_congr rfl
  intro b _
  exact descriptorSpatialMask_antipodal Q ρ m N lam sig J i b x dir
theorem spatialAnchorMask_derivative_bound (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (n : ℕ)
    (G : CellPath → Set UnitCircle) (d : ℝ) (hd : 0 < d) (x : Plane) (j : ℕ) (θ : ℝ) :
    ‖iteratedDeriv j (fun φ => spatialAnchorMask Q ρ n G d hd x (sourceUnitDirection φ)) θ‖ ≤
      ((100:ℝ)^j*angleDerivativeConstant j)*(d⁻¹)^j := by
  by_cases hx : ∃ P ∈ occupiedAnchorPaths Q ρ n, x ∈ (Q.descendant P).carrier
  · obtain ⟨P,hP,hx⟩ := hx
    simpa only [spatialAnchorMask_eq Q hQ ρ n G d hd hP hx,circleTestMask_comp] using
      sourceTestMask_derivatives (G P) d hd j θ
  · push Not at hx
    simp only [spatialAnchorMask_zero Q ρ n G d hd hx,iteratedDeriv_fun_const_zero,norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (angleDerivativeConstant_nonneg j)) (by positivity)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff Topology
theorem symbolDerivativeConstant_one_le (B : ℕ) : 1 ≤ symbolDerivativeConstant B := by
  have : 0 ≤ ∑ n ∈ Finset.range (B+1), (100:ℝ)^n * angleDerivativeConstant n :=
    Finset.sum_nonneg fun n _ => mul_nonneg (by positivity) (angleDerivativeConstant_nonneg n)
  unfold symbolDerivativeConstant
  linarith
theorem symbolDerivativeConstant_dominates {B n : ℕ} (hn : n ≤ B) :
    (100:ℝ)^n * angleDerivativeConstant n ≤ symbolDerivativeConstant B := by
  have h := Finset.single_le_sum
    (fun i (_ : i ∈ Finset.range (B+1)) =>
      mul_nonneg (by positivity : 0 ≤ (100:ℝ)^i) (angleDerivativeConstant_nonneg i))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  unfold symbolDerivativeConstant
  linarith
theorem iteratedDeriv_shift (f : ℝ → ℝ) (j k : ℕ) :
    iteratedDeriv j (iteratedDeriv k f) = iteratedDeriv (j+k) f := by
  induction j with
  | zero => simp
  | succ j ih => rw [iteratedDeriv_succ,ih,Nat.succ_add,iteratedDeriv_succ]
theorem smooth_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
 theorem normalizedMaskFactor_contDiff {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (d : ℝ) (k : ℕ) : ContDiff ℝ ∞ (normalizedMaskFactor w d k) :=
  contDiff_const.mul (smooth_iteratedDeriv hw k)
 theorem normalizedMaskFactor_support (w : ℝ → ℝ) (d : ℝ) (k : ℕ) :
    tsupport (normalizedMaskFactor w d k) ⊆ tsupport w :=
  tsupport_mul_subset_right.trans (iteratedDeriv_tsupport k)
 theorem normalizedMaskFactor_derivative_bound {w : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hzero : ∀ θ, ‖w θ‖ ≤ 1)
    (hall : ∀ n θ, ‖iteratedDeriv n w θ‖ ≤
      ((100:ℝ)^n*angleDerivativeConstant n)*(d⁻¹)^n)
    {B k j : ℕ} (hkj : k+j ≤ B) (θ : ℝ) :
    ‖iteratedDeriv j (normalizedMaskFactor w d k) θ‖ ≤
      (symbolDerivativeConstant B)^k * (symbolDerivativeConstant B*d⁻¹)^j := by
  have hA := symbolDerivativeConstant_one_le B
  have hA0 : 0 ≤ symbolDerivativeConstant B := le_trans zero_le_one hA
  unfold normalizedMaskFactor
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_shift]
  simp only [norm_mul, Real.norm_eq_abs, abs_pow, abs_of_pos hd]
  by_cases hz : j+k = 0
  · have hj : j = 0 := by omega
    have hk : k = 0 := by omega
    subst j; subst k
    simpa only [Nat.zero_add,pow_zero,one_mul,mul_one,iteratedDeriv_zero,Real.norm_eq_abs] using hzero θ
  · have hbudget : j+k ≤ B := by omega
    have hC : (100:ℝ)^(j+k)*angleDerivativeConstant (j+k) ≤
        symbolDerivativeConstant B^(j+k) := by
      apply (symbolDerivativeConstant_dominates hbudget).trans
      exact le_self_pow₀ hA (by omega)
    calc
      _ ≤ d^k * (((100:ℝ)^(j+k)*angleDerivativeConstant (j+k))*(d⁻¹)^(j+k)) :=
        mul_le_mul_of_nonneg_left (hall (j+k) θ) (by positivity)
      _ ≤ d^k * (symbolDerivativeConstant B^(j+k)*(d⁻¹)^(j+k)) := by gcongr
      _ = _ := by
        rw [pow_add,pow_add,mul_pow]
        have he : d^k*(d⁻¹)^k = 1 := by rw [← mul_pow,mul_inv_cancel₀ hd.ne',one_pow]
        calc
          _ = (d^k*(d⁻¹)^k) * (symbolDerivativeConstant B)^k *
              (symbolDerivativeConstant B)^j * (d⁻¹)^j := by ring
          _ = _ := by rw [he]; ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff Topology
 theorem descriptorAngleMask_contDiff (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (b : PolicyDescriptor) (x : Plane) :
    ContDiff ℝ ∞ (descriptorAngleMask Q ρ m N lam sig J i b x) :=
  spatialAnchorMask_contDiff Q hQ _ _ _ _ _ _
 theorem descriptorAngleMask_norm_le_one (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (b : PolicyDescriptor) (x : Plane) (θ : ℝ) :
    ‖descriptorAngleMask Q ρ m N lam sig J i b x θ‖ ≤ 1 := by
  have hb := descriptorSpatialMask_bounds Q hQ ρ m N lam sig J i b x (sourceUnitDirection θ)
  simpa only [descriptorAngleMask,Real.norm_eq_abs,abs_of_nonneg hb.1] using hb.2
 theorem descriptorAngleMask_derivatives (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (b : PolicyDescriptor) (x : Plane) (j : ℕ) (θ : ℝ) :
    ‖iteratedDeriv j (descriptorAngleMask Q ρ m N lam sig J i b x) θ‖ ≤
      ((100:ℝ)^j*angleDerivativeConstant j)*(sourceAngularRadius N sig (descriptorLength b))⁻¹^j :=
  spatialAnchorMask_derivative_bound Q hQ _ _ _ _ _ _ _ _
 theorem inheritedMaskProduct_contDiff {ι : Type} (S : Finset ι) (b : ι → PolicyDescriptor)
    (k : ι → ℕ) (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (x : ι → Plane) :
    ContDiff ℝ ∞ (inheritedMaskProduct S b k Q ρ m N lam sig J i x) := by
  apply contDiff_prod
  intro a _
  exact normalizedMaskFactor_contDiff (descriptorAngleMask_contDiff Q hQ ρ m N lam sig J i (b a) (x a)) _ _
 theorem inheritedMaskProduct_support {ι : Type} [DecidableEq ι]
    (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ)
    (Q : DyadicSquare) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (x : ι → Plane) {a : ι} (ha : a ∈ S) (j : ℕ) :
    tsupport (iteratedDeriv j (inheritedMaskProduct S b k Q ρ m N lam sig J i x)) ⊆
      tsupport (descriptorAngleMask Q ρ m N lam sig J i (b a) (x a)) :=
  (product_iteratedDeriv_support S _ ha j).trans (normalizedMaskFactor_support _ _ _)
 theorem inheritedMaskProduct_bound {ι : Type} [DecidableEq ι]
    (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ)
    (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (x : ι → Plane)
    (K j : ℕ) (hK : ∑ a ∈ S, k a ≤ K) (D : ℝ) (hD : 0 ≤ D)
    (hscale : ∀ a ∈ S, (sourceAngularRadius N sig (descriptorLength (b a)))⁻¹ ≤ D)
    (θ : ℝ) :
    ‖iteratedDeriv j (inheritedMaskProduct S b k Q ρ m N lam sig J i x) θ‖ ≤
      symbolDerivativeConstant (K+j)^(K+j) * ((S.card:ℝ)*D)^j := by
  let A := symbolDerivativeConstant (K+j)
  have hA : 1 ≤ A := symbolDerivativeConstant_one_le _
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hk (a : ι) (ha : a ∈ S) : k a ≤ K :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hK
  have hh := iteratedDeriv_product_bound S
    (fun a => normalizedMaskFactor (descriptorAngleMask Q ρ m N lam sig J i (b a) (x a))
      (sourceAngularRadius N sig (descriptorLength (b a))) (k a))
    (fun a => A^(k a)) (A*D) (mul_nonneg hA0 hD) j
    (fun _ _ => pow_nonneg hA0 _) (fun a _ => normalizedMaskFactor_contDiff
      (descriptorAngleMask_contDiff Q hQ ρ m N lam sig J i (b a) (x a)) _ _)
    (fun a ha n hn θ => (normalizedMaskFactor_derivative_bound (sourceAngularRadius_pos _ _ _)
      (descriptorAngleMask_norm_le_one Q hQ ρ m N lam sig J i (b a) (x a))
      (descriptorAngleMask_derivatives Q hQ ρ m N lam sig J i (b a) (x a))
      (Nat.add_le_add (hk a ha) hn) θ).trans (by
        change A^(k a)*(A*_ )^n ≤ _
        have hp := sourceAngularRadius_pos N sig (descriptorLength (b a))
        gcongr
        exact hscale a ha)) j le_rfl θ
  change ‖iteratedDeriv j (inheritedMaskProduct S b k Q ρ m N lam sig J i x) θ‖ ≤ _ at hh
  apply hh.trans
  rw [Finset.prod_pow_eq_pow_sum]
  calc
    _ ≤ A^K * ((S.card:ℝ)*(A*D))^j := by
      apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA hK) (by positivity)
    _ = A^(K+j)*((S.card:ℝ)*D)^j := by rw [pow_add,mul_pow,mul_pow]; ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff Topology
 theorem spatialAnchorMask_eq_on_child (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) (n : ℕ) (G : CellPath → Set UnitCircle) (d : ℝ) (hd : 0 < d)
    (P : CellPath) (hn : n ≤ P.length) {x y : Plane}
    (hx : x ∈ (Q.descendant P).carrier) (hy : y ∈ (Q.descendant P).carrier) (dir : UnitCircle) :
    spatialAnchorMask Q ρ n G d hd x dir = spatialAnchorMask Q ρ n G d hd y dir := by
  classical
  have hp : (P.take n).length = n := by simp [List.length_take, Nat.min_eq_left hn]
  have hxP := Q.descendant_subset_take hQ P n hx
  have hyP := Q.descendant_subset_take hQ P n hy
  unfold spatialAnchorMask
  apply Finset.sum_congr rfl
  intro c hc
  have hlen : c.length = n := (mem_dyadicPaths n c).mp (Finset.mem_filter.mp hc).1
  by_cases he : c = P.take n
  · subst c; simp [hxP,hyP]
  · have hh := Q.descendants_disjoint hQ (hlen.trans hp.symm) he
    have hxc : x ∉ (Q.descendant c).carrier := fun h => Set.disjoint_left.mp hh h hxP
    have hyc : y ∉ (Q.descendant c).carrier := fun h => Set.disjoint_left.mp hh h hyP
    simp [hxc,hyc]
 theorem descriptorAngleMask_eq_on_child (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ)
    (b : PolicyDescriptor) (P : CellPath) (hb : descriptorAnchor b ≤ P.length)
    {x y : Plane} (hx : x ∈ (Q.descendant P).carrier) (hy : y ∈ (Q.descendant P).carrier) :
    descriptorAngleMask Q ρ m N lam sig J i b x = descriptorAngleMask Q ρ m N lam sig J i b y := by
  funext θ
  exact spatialAnchorMask_eq_on_child Q hQ ρ _ _ _ _ P hb hx hy _
 theorem inheritedMaskProduct_zero_bound {ι : Type} [DecidableEq ι]
    (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ)
    (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (x : ι → Plane)
    (K : ℕ) (hK : ∑ a ∈ S, k a ≤ K) (θ : ℝ) :
    ‖inheritedMaskProduct S b k Q ρ m N lam sig J i x θ‖ ≤ symbolDerivativeConstant K^K := by
  let D := ∑ a ∈ S, (sourceAngularRadius N sig (descriptorLength (b a)))⁻¹
  have hp a : 0 ≤ (sourceAngularRadius N sig (descriptorLength (b a)))⁻¹ :=
    inv_nonneg.mpr (sourceAngularRadius_pos _ _ _).le
  have hD : 0 ≤ D := Finset.sum_nonneg (fun a _ => hp a)
  have hh := inheritedMaskProduct_bound S b k Q hQ ρ m N lam sig J i x K 0 hK D hD
    (fun a ha => Finset.single_le_sum (fun a _ => hp a) ha) θ
  simpa using hh
 theorem inheritedMaskProduct_split {ι : Type} [DecidableEq ι]
    (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ)
    (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (P : CellPath)
    {x z : Plane} (hx : x ∈ (Q.descendant P).carrier) (hz : z ∈ (Q.descendant P).carrier) :
    inheritedMaskProduct S b k Q ρ m N lam sig J i (fun _ => x) =
      fun θ => inheritedMaskProduct (S.filter fun a => descriptorAnchor (b a) ≤ P.length)
        b k Q ρ m N lam sig J i (fun _ => z) θ *
      inheritedMaskProduct (S.filter fun a => P.length < descriptorAnchor (b a))
        b k Q ρ m N lam sig J i (fun _ => x) θ := by
  classical
  funext θ
  have he : inheritedMaskProduct (S.filter fun a => descriptorAnchor (b a) ≤ P.length)
      b k Q ρ m N lam sig J i (fun _ => x) θ =
      inheritedMaskProduct (S.filter fun a => descriptorAnchor (b a) ≤ P.length)
      b k Q ρ m N lam sig J i (fun _ => z) θ := by
    apply Finset.prod_congr rfl
    intro a ha
    have ha := (Finset.mem_filter.mp ha).2
    rw [descriptorAngleMask_eq_on_child Q hQ ρ m N lam sig J i (b a) P ha hx hz]
  rw [← he]
  unfold inheritedMaskProduct
  symm
  convert Finset.prod_filter_mul_prod_filter_not S (fun a => descriptorAnchor (b a) ≤ P.length)
    (fun a => normalizedMaskFactor (descriptorAngleMask Q ρ m N lam sig J i (b a) x)
      (sourceAngularRadius N sig (descriptorLength (b a))) (k a) θ) using 1
  simp
 theorem inheritedMaskProduct_removed_bound {ι : Type} [DecidableEq ι]
    (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ)
    (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (P : CellPath) (z : Plane)
    (K : ℕ) (hK : ∑ a ∈ S, k a ≤ K) (θ : ℝ) :
    ‖inheritedMaskProduct (S.filter fun a => descriptorAnchor (b a) ≤ P.length)
      b k Q ρ m N lam sig J i (fun _ => z) θ‖ ≤ symbolDerivativeConstant K^K := by
  apply inheritedMaskProduct_zero_bound _ _ _ Q hQ _ _ _ _ _ _ _ _ K _ θ
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => Nat.zero_le _)).trans hK
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
 theorem sourceAngularTransform_factor (ρ : Measure Plane) (X : Set Plane)
    (hX : MeasurableSet X) (M : ℝ) (b c : Plane → UnitCircle → ℂ) (a : UnitCircle → ℂ)
    (he : ∀ x ∈ X, ∀ ω, b x ω = a ω * c x ω) (r : ℝ) (ω : UnitCircle) :
    sourceAngularTransform ρ X M b r ω = a ω * sourceAngularTransform ρ X M c r ω := by
  unfold sourceAngularTransform
  have hh : (∫ x in X, Complex.exp (Complex.I*(r:ℂ)*(inner ℝ (ω:Plane) x:ℂ))*b x ω ∂ρ) =
      ∫ x in X, a ω*(Complex.exp (Complex.I*(r:ℂ)*(inner ℝ (ω:Plane) x:ℂ))*c x ω) ∂ρ := by
    apply setIntegral_congr_fun hX
    intro x hx
    dsimp only
    rw [he x hx ω]
    ring
  rw [hh,integral_const_mul]
  simp only [Complex.real_smul]
  ring
 theorem sourceAngularMoment_le_of_enorm (U V : ℝ × UnitCircle → ℂ)
    (C : ℝ≥0∞) (hC : C ≠ ∞) (h : ∀ z, ‖U z‖ₑ ≤ C*‖V z‖ₑ) (r : ℝ) :
    sourceAngularMoment U r ≤ C^2 * sourceAngularMoment V r := by
  unfold sourceAngularMoment
  calc
    _ ≤ ∫⁻ ω, (C*‖V (r,ω)‖ₑ)^2 ∂sourceArcLength :=
      lintegral_mono (fun ω => pow_le_pow_left' (h (r,ω)) 2)
    _ = _ := by simp_rw [mul_pow]; exact lintegral_const_mul' _ _ (ENNReal.pow_ne_top hC)
 theorem sourceAngularH_le_of_enorm (a v : ℝ) (Ψ : ℝ → ℝ)
    (U₁ U₂ V₁ V₂ : ℝ × UnitCircle → ℂ) (C₁ C₂ : ℝ≥0∞)
    (hC₁ : C₁ ≠ ∞) (hC₂ : C₂ ≠ ∞)
    (h₁ : ∀ z, ‖U₁ z‖ₑ ≤ C₁*‖V₁ z‖ₑ) (h₂ : ∀ z, ‖U₂ z‖ₑ ≤ C₂*‖V₂ z‖ₑ) :
    sourceAngularH a v Ψ U₁ U₂ ≤ (C₁^2*C₂^2)*sourceAngularH a v Ψ V₁ V₂ := by
  unfold sourceAngularH
  calc
    _ ≤ ENNReal.ofReal ((2:ℝ)^(2*(v-a))) * ∫⁻ r,
        (C₁^2*sourceAngularMoment V₁ r)*(C₂^2*sourceAngularMoment V₂ r)
          ∂sourceAngularShellMeasure v Ψ := by
      apply mul_le_mul_right
      apply lintegral_mono
      intro r
      exact mul_le_mul' (sourceAngularMoment_le_of_enorm U₁ V₁ C₁ hC₁ h₁ r)
        (sourceAngularMoment_le_of_enorm U₂ V₂ C₂ hC₂ h₂ r)
    _ = _ := by
      simp_rw [show ∀ r, (C₁^2*sourceAngularMoment V₁ r)*(C₂^2*sourceAngularMoment V₂ r) =
        (C₁^2*C₂^2)*(sourceAngularMoment V₁ r*sourceAngularMoment V₂ r) from fun r => by ring]
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.pow_ne_top hC₁) (ENNReal.pow_ne_top hC₂))]
      ring
 theorem inherited_transform_drop {ι : Type} [DecidableEq ι]
    (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ)
    (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (P : CellPath) (h : Plane → ℂ)
    {z : Plane} (hz : z ∈ (Q.descendant P).carrier) (M r : ℝ) (ω : UnitCircle) :
    sourceAngularTransform ρ (Q.descendant P).carrier M
      (inheritedCircleSymbol S b k Q ρ m N lam sig J i h) r ω =
      (inheritedMaskProduct (S.filter fun a => descriptorAnchor (b a) ≤ P.length)
        b k Q ρ m N lam sig J i (fun _ => z) (sourceAngle ω):ℂ) *
      sourceAngularTransform ρ (Q.descendant P).carrier M
        (inheritedCircleSymbol (S.filter fun a => P.length < descriptorAnchor (b a))
          b k Q ρ m N lam sig J i h) r ω := by
  apply sourceAngularTransform_factor ρ _ (Q.descendant P).measurable
  intro x hx ω
  unfold inheritedCircleSymbol
  rw [inheritedMaskProduct_split S b k Q hQ ρ m N lam sig J i P hx hz]
  simp only [Complex.ofReal_mul]
  ring
 theorem inherited_transform_drop_enorm {ι : Type} [DecidableEq ι]
    (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ)
    (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (P : CellPath) (h : Plane → ℂ)
    (K : ℕ) (hK : ∑ a ∈ S, k a ≤ K) {z : Plane} (hz : z ∈ (Q.descendant P).carrier)
    (M r : ℝ) (ω : UnitCircle) :
    ‖sourceAngularTransform ρ (Q.descendant P).carrier M
      (inheritedCircleSymbol S b k Q ρ m N lam sig J i h) r ω‖ₑ ≤
      ENNReal.ofReal (symbolDerivativeConstant K^K) *
      ‖sourceAngularTransform ρ (Q.descendant P).carrier M
        (inheritedCircleSymbol (S.filter fun a => P.length < descriptorAnchor (b a))
          b k Q ρ m N lam sig J i h) r ω‖ₑ := by
  rw [inherited_transform_drop S b k Q hQ ρ m N lam sig J i P h hz, enorm_mul]
  apply mul_le_mul_left
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  simpa only [Complex.norm_real] using
    inheritedMaskProduct_removed_bound S b k Q hQ ρ m N lam sig J i P z K hK (sourceAngle ω)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff Topology
 theorem sourceAngularRadius_inv (N : ℕ) (sig : ℝ) (l : ℕ) :
    (sourceAngularRadius N sig l)⁻¹ = max 1 ((2:ℝ)^l*((2:ℝ)^N)^(-50*sig)) := by
  have hp : 0 < 1/(2:ℝ)^l*((2:ℝ)^N)^(50*sig) := by positivity
  have he : (1/(2:ℝ)^l*((2:ℝ)^N)^(50*sig))⁻¹ =
      (2:ℝ)^l*((2:ℝ)^N)^(-50*sig) := by
    rw [mul_inv_rev,inv_div,div_one,show -50*sig = -(50*sig) by ring,Real.rpow_neg (by positivity)]
    ring
  unfold sourceAngularRadius
  rcases le_total 1 (1/(2:ℝ)^l*((2:ℝ)^N)^(50*sig)) with h | h
  · rw [min_eq_left h,inv_one,← he,max_eq_left (by simpa using inv_anti₀ zero_lt_one h)]
  · rw [min_eq_right h,he,← he,max_eq_right (by simpa using inv_anti₀ hp h)]
 theorem sourceAngularRadius_inv_mono (N : ℕ) (sig : ℝ) {l L : ℕ} (h : l ≤ L) :
    (sourceAngularRadius N sig l)⁻¹ ≤ (sourceAngularRadius N sig L)⁻¹ := by
  rw [sourceAngularRadius_inv,sourceAngularRadius_inv]
  apply max_le_max_left
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (by positivity)
 theorem sourceSymbolScale_pos (N : ℕ) (sig : ℝ) (L : ℕ) : 0 < sourceSymbolScale N sig L := by
  unfold sourceSymbolScale
  positivity
 theorem uniform_inheritedMaskProduct_bound {sig : ℝ} (hsig : 0 < sig) (K j : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ),
    S.card ≤ (N+1)^3+1 → (∑ a ∈ S, k a) ≤ K →
    ∀ L : ℕ, (∀ a ∈ S, descriptorLength (b a) ≤ L) →
    ∀ Q : DyadicSquare, 0 < Q.side → ∀ (ρ : Measure Plane) (m : ℝ → ℝ)
    (lam : ℝ) (J i : ℕ) (x : ι → Plane) (θ : ℝ),
    ‖iteratedDeriv j (inheritedMaskProduct S b k Q ρ m N lam sig J i x) θ‖ ≤
      symbolDerivativeConstant (K+j)^(K+j) * sourceSymbolScale N sig L^j := by
  obtain ⟨N₁,h₁⟩ := fixed_polynomial_subpower 3 (half_pos hsig)
  obtain ⟨N₂,h₂⟩ := fixed_constant_absorbed (half_pos hsig) 2
  refine ⟨max N₁ N₂,?_⟩
  intro N hN ι inst S b k hcard hK L hL Q hQ ρ m lam J i x θ
  have hpol : (S.card:ℝ) ≤ ((2:ℝ)^N)^sig := by
    have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
    have hc : (S.card:ℝ) ≤ ((N:ℝ)+1)^3+1 := by exact_mod_cast hcard
    have hc' : ((N:ℝ)+1)^3+1 ≤ 2*(4*(N:ℝ)+1)^3 := by
      nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ (N:ℝ)+1)
        (by linarith : (N:ℝ)+1 ≤ 4*(N:ℝ)+1) 3,
        one_le_pow₀ (by linarith : (1:ℝ) ≤ 4*(N:ℝ)+1) (n := 3)]
    apply (hc.trans hc').trans
    calc
      _ ≤ ((2:ℝ)^N)^(sig/2)*((2:ℝ)^N)^(sig/2) :=
        mul_le_mul (h₂ N ((le_max_right _ _).trans hN))
          (h₁ N ((le_max_left _ _).trans hN)) (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have hd := sourceAngularRadius_pos N sig L
  apply (inheritedMaskProduct_bound S b k Q hQ ρ m N lam sig J i x K j hK
    (sourceAngularRadius N sig L)⁻¹ (by positivity)
    (fun a ha => sourceAngularRadius_inv_mono N sig (hL a ha)) θ).trans
  have hC : 0 ≤ symbolDerivativeConstant (K+j) := zero_le_one.trans (symbolDerivativeConstant_one_le _)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hC _)
  apply pow_le_pow_left₀ (by positivity)
  rw [sourceSymbolScale,← sourceAngularRadius_inv]
  exact mul_le_mul_of_nonneg_right hpol (by positivity)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff Topology
 theorem periodic_iteratedDeriv {f : ℝ → ℝ} {p : ℝ} (hp : Function.Periodic f p) (j : ℕ) :
    Function.Periodic (iteratedDeriv j f) p := by
  have he : (fun x => f (x+p)) = f := funext hp
  have hh := iteratedDeriv_comp_add_const j f p
  rw [he] at hh
  intro x
  exact (congrFun hh x).symm
 theorem inheritedMaskProduct_periodic {ι : Type} (S : Finset ι) (b : ι → PolicyDescriptor)
    (k : ι → ℕ) (Q : DyadicSquare) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (x : ι → Plane) :
    Function.Periodic (inheritedMaskProduct S b k Q ρ m N lam sig J i x) Real.pi := by
  have hp a : Function.Periodic (descriptorAngleMask Q ρ m N lam sig J i (b a) (x a)) Real.pi := by
    intro θ
    exact (congrArg (descriptorSpatialMask Q ρ m N lam sig J i (b a) (x a))
      (sourceUnitDirection_add_pi θ)).trans (descriptorSpatialMask_antipodal _ _ _ _ _ _ _ _ _ _ _)
  intro θ
  apply Finset.prod_congr rfl
  intro a _
  unfold normalizedMaskFactor
  rw [periodic_iteratedDeriv (hp a) (k a) θ]
 theorem periodic_sourceAngle {f : ℝ → ℝ} (hf : Function.Periodic f (2*Real.pi)) (θ : ℝ) :
    f (sourceAngle (sourceUnitDirection θ)) = f θ := by
  rw [sourceAngle_sourceUnitDirection]
  have he := Complex.arg_cos_add_sin_mul_I_sub θ
  simp only [← Complex.ofReal_cos,← Complex.ofReal_sin] at he
  rw [sub_eq_iff_eq_add] at he
  rw [he]
  have hp := hf.int_mul ⌊(Real.pi-θ)/(2*Real.pi)⌋
  simpa only [mul_comm,add_comm] using hp θ
 theorem inheritedCircleSymbol_comp {ι : Type} (S : Finset ι) (b : ι → PolicyDescriptor)
    (k : ι → ℕ) (Q : DyadicSquare) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : Plane → ℂ) (x : Plane) (θ : ℝ) :
    inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (sourceUnitDirection θ) =
      h x * (inheritedMaskProduct S b k Q ρ m N lam sig J i (fun _ => x) θ : ℂ) := by
  have hp := (inheritedMaskProduct_periodic S b k Q ρ m N lam sig J i (fun _ => x)).nat_mul 2
  have hp' : Function.Periodic (inheritedMaskProduct S b k Q ρ m N lam sig J i (fun _ => x))
      (2*Real.pi) := by simpa using hp
  unfold inheritedCircleSymbol
  rw [periodic_sourceAngle hp']
 theorem iteratedDeriv_ofReal {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    iteratedDeriv j (fun θ => (f θ : ℂ)) = fun θ => ((iteratedDeriv j f θ : ℝ) : ℂ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext θ
    have hd := (hf.differentiable_iteratedDeriv j
      (by exact_mod_cast (ENat.natCast_lt_top j))).differentiableAt (x := θ)
    simpa only [iteratedDeriv_succ] using hd.hasDerivAt.ofReal_comp.deriv
 theorem inheritedCircleSymbol_contDiff {ι : Type} (S : Finset ι) (b : ι → PolicyDescriptor)
    (k : ι → ℕ) (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : Plane → ℂ) (x : Plane) :
    ContDiff ℝ ∞ (fun θ => inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (sourceUnitDirection θ)) := by
  simp only [inheritedCircleSymbol_comp]
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (inheritedMaskProduct_contDiff S b k Q hQ ρ m N lam sig J i (fun _ => x)))
 theorem inheritedCircleSymbol_derivative_norm {ι : Type} (S : Finset ι) (b : ι → PolicyDescriptor)
    (k : ι → ℕ) (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : Plane → ℂ) (x : Plane) (j : ℕ) (θ : ℝ) :
    ‖iteratedDeriv j (fun φ => inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (sourceUnitDirection φ)) θ‖ =
      ‖h x‖ * ‖iteratedDeriv j (inheritedMaskProduct S b k Q ρ m N lam sig J i (fun _ => x)) θ‖ := by
  simp only [inheritedCircleSymbol_comp, iteratedDeriv_const_mul_field,
    iteratedDeriv_ofReal (inheritedMaskProduct_contDiff S b k Q hQ ρ m N lam sig J i (fun _ => x)),
    norm_mul,Complex.norm_real]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff
 theorem imaginaryExponential_contDiff : ContDiff ℝ ∞ imaginaryExponential := by
  unfold imaginaryExponential
  have hf : ContDiff ℝ ∞ (fun t : ℝ => (t:ℂ)) := Complex.ofRealCLM.contDiff
  fun_prop
 theorem imaginaryExponential_hasDerivAt (t : ℝ) :
    HasDerivAt imaginaryExponential (Complex.I*imaginaryExponential t) t := by
  unfold imaginaryExponential
  convert (((hasDerivAt_id t).ofReal_comp.const_mul Complex.I).cexp) using 1 <;>
    simp [mul_comm]
 theorem imaginaryExponential_iteratedDeriv (n : ℕ) :
    iteratedDeriv n imaginaryExponential = fun t => Complex.I^n * imaginaryExponential t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    rw [((imaginaryExponential_hasDerivAt t).const_mul (Complex.I^n)).deriv,pow_succ]
    ring
 theorem imaginaryExponential_derivative_norm (n : ℕ) (t : ℝ) :
    ‖iteratedDeriv n imaginaryExponential t‖ = 1 := by
  rw [imaginaryExponential_iteratedDeriv]
  simp [imaginaryExponential,Complex.norm_exp,Complex.mul_re]
 theorem imaginaryExponential_taylor_bound (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖imaginaryExponential t - imaginaryTaylor n t‖ ≤ t^(n+1)/(n.factorial:ℝ) := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · simp [imaginaryTaylor,imaginaryExponential,zero_pow_eq]
  have hd : UniqueDiffOn ℝ (Icc 0 t) := uniqueDiffOn_Icc ht
  have hs (k : ℕ) : ContDiff ℝ k imaginaryExponential :=
    imaginaryExponential_contDiff.of_le (by exact_mod_cast (le_top : (k:ℕ∞) ≤ ⊤))
  have hh := taylor_mean_remainder_bound ht.le (hs (n+1)).contDiffOn
    (show t ∈ Icc 0 t from ⟨ht.le,le_rfl⟩) (C := 1) (fun y hy => by
      rw [iteratedDerivWithin_eq_iteratedDeriv hd (hs (n+1)).contDiffAt hy,
        imaginaryExponential_derivative_norm])
  have he : taylorWithinEval imaginaryExponential n (Icc 0 t) 0 t = imaginaryTaylor n t := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [iteratedDerivWithin_eq_iteratedDeriv hd (hs k).contDiffAt (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl,ht.le⟩),
      imaginaryExponential_iteratedDeriv]
    simp [imaginaryExponential]
  simpa only [he,sub_zero,one_mul] using hh
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped FourierTransform SchwartzMap RealInnerProductSpace
 theorem fourier_quadraticGaussian {a : ℂ} (ha : 0 < a.re) (ξ : ℝ) :
    𝓕 (fun x : ℝ => Complex.exp (-a*(x:ℂ)^2)) ξ = quadraticFourierKernel a ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have he (x : ℝ) : ((-2*Real.pi*x*ξ:ℝ):ℂ)*Complex.I =
      Complex.I * ((-2*Real.pi*ξ:ℝ):ℂ) * (x:ℂ) := by push_cast; ring
  simp_rw [smul_eq_mul,he]
  rw [fourierIntegral_gaussian ha]
  unfold quadraticFourierKernel
  congr 3
  push_cast
  ring
 theorem quadraticGaussian_pairing {a : ℂ} (ha : 0 < a.re) (φ : 𝓢(ℝ,ℂ)) :
    (∫ x : ℝ, Complex.exp (-a*(x:ℂ)^2) * 𝓕 φ x) =
      ∫ ξ : ℝ, quadraticFourierKernel a ξ * φ ξ := by
  have hh := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_inner (integrable_cexp_neg_mul_sq ha) φ.integrable
  have hflip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
    ext; rfl
  rw [hflip] at hh
  have he : (∫ x : ℝ, Complex.exp (-a*(x:ℂ)^2) * 𝓕 φ x) =
      ∫ ξ : ℝ, 𝓕 (fun x : ℝ => Complex.exp (-a*(x:ℂ)^2)) ξ * φ ξ := by
    simpa only [smul_eq_mul] using! hh.symm
  rw [he]
  simp only [fourier_quadraticGaussian ha]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
 theorem quadratic_exponential_norm_le_one {a : ℂ} (ha : 0 ≤ a.re) (s : ℝ) :
    ‖Complex.exp (-((s:ℂ)^2)/(4*a))‖ ≤ 1 := by
  have he : -((s:ℂ)^2)/(4*a) = ((-s^2/4:ℝ):ℂ)*a⁻¹ := by
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he,Complex.norm_exp,Complex.re_ofReal_mul]
  apply Real.exp_le_one_iff.mpr
  have hi : 0 ≤ a⁻¹.re := by rw [Complex.inv_re]; exact div_nonneg ha (Complex.normSq_nonneg _)
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg s)) (by norm_num)) hi
 theorem quadraticFourierKernel_norm_bound {a : ℂ} (ha : 0 ≤ a.re)
    {b : ℝ} (hb : 0 < b) (hn : b ≤ ‖a‖) (ξ : ℝ) :
    ‖quadraticFourierKernel a ξ‖ ≤ (Real.pi/b)^(1/2:ℝ) := by
  unfold quadraticFourierKernel
  rw [norm_mul]
  have hpow : ‖((Real.pi:ℂ)/a)^(1/2:ℂ)‖ = (Real.pi/‖a‖)^(1/2:ℝ) := by
    convert Complex.norm_cpow_real ((Real.pi:ℂ)/a) (1/2:ℝ) using 1 <;>
      simp [Complex.norm_real, abs_of_pos Real.pi_pos]
  rw [hpow]
  calc
    _ ≤ (Real.pi/‖a‖)^(1/2:ℝ)*1 := mul_le_mul_of_nonneg_left
      (quadratic_exponential_norm_le_one ha _) (by positivity)
    _ ≤ _ := by
      rw [mul_one]
      exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left Real.pi_pos.le hb hn) (by norm_num)
 theorem quadraticFourierKernel_damped_bound {b : ℝ} (hb : 0 < b) {ε : ℝ}
    (hε : 0 ≤ ε) (ξ : ℝ) :
    ‖quadraticFourierKernel ((ε:ℂ)+(b:ℂ)*Complex.I) ξ‖ ≤ (Real.pi/b)^(1/2:ℝ) := by
  apply quadraticFourierKernel_norm_bound (by simpa using hε) hb
  have hh := Complex.abs_im_le_norm ((ε:ℂ)+(b:ℂ)*Complex.I)
  simpa [abs_of_pos hb] using hh
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped FourierTransform SchwartzMap Topology
 theorem quadraticFourierKernel_continuous_damping {b : ℝ} (hb : 0 < b) (ξ : ℝ) :
    ContinuousAt (fun ε : ℝ => quadraticFourierKernel ((ε:ℂ)+(b:ℂ)*Complex.I) ξ) 0 := by
  have hn : (b:ℂ)*Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne') Complex.I_ne_zero
  unfold quadraticFourierKernel
  apply ContinuousAt.mul
  · have ht : ContinuousAt (fun ε : ℝ => (Real.pi:ℂ)/((ε:ℂ)+(b:ℂ)*Complex.I)) 0 :=
      continuousAt_const.div (by fun_prop) (by simpa using hn)
    have hp : ContinuousAt (fun z : ℂ => z^(1/2:ℂ))
        ((Real.pi:ℂ)/((0:ℂ)+(b:ℂ)*Complex.I)) :=
      Complex.continuousAt_cpow_const_of_re_pos
        (Or.inl (show 0 ≤ ((Real.pi:ℂ)/((0:ℂ)+(b:ℂ)*Complex.I)).re by simp [Complex.div_re]))
        (show 0 < (1/2:ℂ).re by norm_num)
    exact hp.comp (f := fun ε : ℝ => (Real.pi:ℂ)/((ε:ℂ)+(b:ℂ)*Complex.I)) (x := 0) ht
  · apply Complex.continuous_exp.continuousAt.comp
    exact continuousAt_const.div (by fun_prop) (by simpa using mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) hn)
 theorem quadraticFourierKernel_integral_limit {b : ℝ} (hb : 0 < b) (φ : 𝓢(ℝ,ℂ)) :
    Tendsto (fun c : ℝ => ∫ ξ : ℝ,
      quadraticFourierKernel (((c⁻¹:ℝ):ℂ)+(b:ℂ)*Complex.I) ξ * φ ξ) atTop
      (𝓝 (∫ ξ : ℝ, quadraticFourierKernel ((b:ℂ)*Complex.I) ξ * φ ξ)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun ξ => (Real.pi/b)^(1/2:ℝ)*‖φ ξ‖) _ _ (φ.integrable.norm.const_mul _) _
  · filter_upwards with c
    exact (show Continuous (fun ξ : ℝ =>
      quadraticFourierKernel (((c⁻¹:ℝ):ℂ)+(b:ℂ)*Complex.I) ξ * φ ξ) by
        unfold quadraticFourierKernel; fun_prop).aestronglyMeasurable
  · filter_upwards [Ici_mem_atTop (0:ℝ)] with c hc
    filter_upwards with ξ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (quadraticFourierKernel_damped_bound hb (inv_nonneg.mpr hc) ξ) (norm_nonneg _)
  · filter_upwards with ξ
    have hh := (quadraticFourierKernel_continuous_damping hb ξ).tendsto.comp tendsto_inv_atTop_zero
    simpa using hh.mul_const (φ ξ)
 theorem quadraticGaussian_integral_limit {b : ℝ} (φ : 𝓢(ℝ,ℂ)) :
    Tendsto (fun c : ℝ => ∫ x : ℝ,
      Complex.exp (-(((c⁻¹:ℝ):ℂ)+(b:ℂ)*Complex.I)*(x:ℂ)^2) * 𝓕 φ x) atTop
      (𝓝 (∫ x : ℝ, Complex.exp (-((b:ℂ)*Complex.I)*(x:ℂ)^2) * 𝓕 φ x)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖𝓕 φ x‖) _ _ (𝓕 φ).integrable.norm _
  · filter_upwards with c
    exact (show Continuous (fun x : ℝ =>
      Complex.exp (-(((c⁻¹:ℝ):ℂ)+(b:ℂ)*Complex.I)*(x:ℂ)^2) * 𝓕 φ x) by fun_prop).aestronglyMeasurable
  · filter_upwards [Ici_mem_atTop (0:ℝ)] with c hc
    filter_upwards with x
    rw [norm_mul]
    have hh : ‖Complex.exp (-(((c⁻¹:ℝ):ℂ)+(b:ℂ)*Complex.I)*(x:ℂ)^2)‖ ≤ 1 := by
      rw [Complex.norm_exp]
      apply Real.exp_le_one_iff.mpr
      simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.add_re,Complex.add_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,← Complex.ofReal_pow]
      simp only [mul_zero,add_zero,zero_add,sub_zero,mul_one]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr hc)) (sq_nonneg x)
    exact (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans_eq (one_mul _)
  · filter_upwards with x
    have hh := ((tendsto_inv_atTop_zero.ofReal.add_const ((b:ℂ)*Complex.I)).neg.mul_const ((x:ℂ)^2)).cexp
    simpa using hh.mul_const (𝓕 φ x)
 theorem quadratic_oscillatory_pairing {b : ℝ} (hb : 0 < b) (φ : 𝓢(ℝ,ℂ)) :
    (∫ x : ℝ, Complex.exp (-((b:ℂ)*Complex.I)*(x:ℂ)^2) * 𝓕 φ x) =
      ∫ ξ : ℝ, quadraticFourierKernel ((b:ℂ)*Complex.I) ξ * φ ξ := by
  have he : (fun c : ℝ => ∫ x : ℝ,
      Complex.exp (-(((c⁻¹:ℝ):ℂ)+(b:ℂ)*Complex.I)*(x:ℂ)^2) * 𝓕 φ x) =ᶠ[atTop]
      (fun c : ℝ => ∫ ξ : ℝ,
      quadraticFourierKernel (((c⁻¹:ℝ):ℂ)+(b:ℂ)*Complex.I) ξ * φ ξ) := by
    filter_upwards [Ioi_mem_atTop (0:ℝ)] with c hc
    exact quadraticGaussian_pairing (a := ((c⁻¹:ℝ):ℂ)+(b:ℂ)*Complex.I)
      (by simpa using inv_pos.mpr (show 0 < c from hc)) φ
  exact tendsto_nhds_unique (quadraticGaussian_integral_limit φ)
    ((quadraticFourierKernel_integral_limit hb φ).congr' he.symm)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped FourierTransform SchwartzMap
 theorem quadratic_fresnel_coefficient {b : ℝ} (hb : 0 < b) :
    ((Real.pi:ℂ)/((b:ℂ)*Complex.I))^(1/2:ℂ) =
      (((Real.pi/b)^(1/2:ℝ):ℝ):ℂ) * Complex.exp (-(Real.pi:ℂ)/4*Complex.I) := by
  have hr : 0 < Real.pi/b := div_pos Real.pi_pos hb
  have hi : -Complex.I ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have he : (Real.pi:ℂ)/((b:ℂ)*Complex.I) = ((Real.pi/b:ℝ):ℂ)*(-Complex.I) := by
    push_cast
    field_simp
    simp [Complex.I_sq,div_eq_mul_inv]
  rw [he,Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hi),
    Complex.log_ofReal_mul hr hi,Complex.log_neg_I]
  have hex : (((Real.log (Real.pi/b):ℝ):ℂ)+(-((Real.pi:ℂ)/2)*Complex.I))*(1/2:ℂ) =
      ((Real.log (Real.pi/b):ℝ):ℂ)*(1/2:ℂ) + (-(Real.pi:ℂ)/4*Complex.I) := by ring
  rw [hex,Complex.exp_add]
  congr 1
  rw [Real.rpow_def_of_pos hr]
  push_cast
  rfl
 theorem quadratic_imaginary_exponent {b : ℝ} (hb : 0 < b) (s : ℝ) :
    -((s:ℂ)^2)/(4*((b:ℂ)*Complex.I)) = Complex.I*((s:ℂ)^2/(4*(b:ℂ))) := by
  field_simp [Complex.ofReal_ne_zero.mpr hb.ne']
  simp [Complex.I_sq]
 theorem quadratic_stationary_identity {b : ℝ} (hb : 0 < b) (φ : 𝓢(ℝ,ℂ)) :
    (∫ x : ℝ, Complex.exp (-((b:ℂ)*Complex.I)*(x:ℂ)^2) * φ x) =
      ((((Real.pi/b)^(1/2:ℝ):ℝ):ℂ)*Complex.exp (-(Real.pi:ℂ)/4*Complex.I)) *
      ∫ ξ : ℝ, Complex.exp (Complex.I*(((2*Real.pi*ξ:ℝ):ℂ)^2/(4*(b:ℂ)))) * 𝓕⁻ φ ξ := by
  have hh := quadratic_oscillatory_pairing hb (𝓕⁻ φ)
  simp only [FourierTransform.fourier_fourierInv_eq] at hh
  rw [hh]
  simp only [quadraticFourierKernel,quadratic_fresnel_coefficient hb,quadratic_imaginary_exponent hb]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped FourierTransform SchwartzMap
 theorem schwartz_monomial_integrable (φ : 𝓢(ℝ,ℂ)) (p : ℕ) :
    Integrable (fun x : ℝ => (x:ℂ)^p * φ x) := by
  apply (φ.integrable_pow_mul volume p).mono' (by fun_prop)
  filter_upwards with x
  simp [norm_pow, Complex.norm_real]
 theorem imaginaryTaylor_quadratic_integrable (φ : 𝓢(ℝ,ℂ)) (n : ℕ) (β : ℝ) :
    Integrable (fun x => imaginaryTaylor n (β*x^2) * φ x) := by
  have he : (fun x => imaginaryTaylor n (β*x^2)*φ x) =
      fun x : ℝ => ∑ k ∈ Finset.range (n+1),
        ((((k.factorial:ℝ)⁻¹*β^k):ℝ):ℂ)*Complex.I^k * ((x:ℂ)^(2*k)*φ x) := by
    funext x
    unfold imaginaryTaylor
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,mul_pow,pow_mul]
    ring
  rw [he]
  apply integrable_finsetSum
  intro k _
  exact (schwartz_monomial_integrable φ (2*k)).const_mul _
 theorem imaginaryExponential_quadratic_integrable (φ : 𝓢(ℝ,ℂ)) (β : ℝ) :
    Integrable (fun x => imaginaryExponential (β*x^2)*φ x) := by
  apply φ.integrable.norm.mono' (by unfold imaginaryExponential; fun_prop)
  filter_upwards with x
  have h := imaginaryExponential_derivative_norm 0 (β*x^2)
  simp only [iteratedDeriv_zero] at h
  rw [norm_mul,h,one_mul]
 theorem quadratic_taylor_integral_bound (φ : 𝓢(ℝ,ℂ)) (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    ‖(∫ x, imaginaryExponential (β*x^2)*φ x) - (∫ x, imaginaryTaylor n (β*x^2)*φ x)‖ ≤
      (β^(n+1)/(n.factorial:ℝ)) * ∫ x : ℝ, ‖x‖^(2*(n+1))*‖φ x‖ := by
  rw [← integral_sub (imaginaryExponential_quadratic_integrable φ β)
    (imaginaryTaylor_quadratic_integrable φ n β),← integral_const_mul]
  apply norm_integral_le_of_norm_le
    ((φ.integrable_pow_mul volume (2*(n+1))).const_mul _) _
  filter_upwards with x
  rw [← sub_mul,norm_mul]
  have ht : 0 ≤ β*x^2 := mul_nonneg hβ (sq_nonneg x)
  calc
    _ ≤ ((β*x^2)^(n+1)/(n.factorial:ℝ))*‖φ x‖ :=
      mul_le_mul_of_nonneg_right (imaginaryExponential_taylor_bound n ht) (norm_nonneg _)
    _ = _ := by
      rw [Real.norm_eq_abs,pow_mul,sq_abs,mul_pow]
      ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped FourierTransform SchwartzMap
 theorem schwartz_fourier_derivative_zero (φ : 𝓢(ℝ,ℂ)) (n : ℕ) :
    iteratedDeriv n (fun x => 𝓕 φ x) 0 =
      (-2*(Real.pi:ℂ)*Complex.I)^n * ∫ x : ℝ, (x:ℂ)^n*φ x := by
  have hh := Real.iteratedDeriv_fourier (f := (φ : ℝ → ℂ)) (N := (⊤ : ℕ∞))
    (fun k _ => by simpa only [Complex.real_smul,Complex.ofReal_pow] using schwartz_monomial_integrable φ k) (n := n) (by simp)
  have hh := congrFun hh 0
  simp only [Real.fourier_eq,inner_zero_right,neg_zero,AddChar.map_zero_eq_one,one_smul,smul_eq_mul] at hh
  change iteratedDeriv n (fun x => 𝓕 φ x) 0 = _ at hh
  rw [hh]
  simp only [mul_pow,mul_assoc]
  simp_rw [integral_const_mul]
 theorem schwartz_inverse_moment (φ : 𝓢(ℝ,ℂ)) (n : ℕ) :
    (∫ x : ℝ, (x:ℂ)^n*𝓕⁻ φ x) =
      ((-2*(Real.pi:ℂ)*Complex.I)^n)⁻¹ * iteratedDeriv n (φ : ℝ → ℂ) 0 := by
  have hh := schwartz_fourier_derivative_zero (𝓕⁻ φ) n
  simp only [FourierTransform.fourier_fourierInv_eq] at hh
  have hn : (-2*(Real.pi:ℂ)*Complex.I)^n ≠ 0 := pow_ne_zero _
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  rw [hh,← mul_assoc,inv_mul_cancel₀ hn,one_mul]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped FourierTransform SchwartzMap
 theorem imaginaryTaylor_integral (φ : 𝓢(ℝ,ℂ)) (n : ℕ) (β : ℝ) :
    (∫ x, imaginaryTaylor n (β*x^2)*φ x) =
      ∑ k ∈ Finset.range (n+1),
        ((((k.factorial:ℝ)⁻¹*β^k):ℝ):ℂ)*Complex.I^k * ∫ x : ℝ, (x:ℂ)^(2*k)*φ x := by
  have he : (fun x => imaginaryTaylor n (β*x^2)*φ x) =
      fun x : ℝ => ∑ k ∈ Finset.range (n+1),
        ((((k.factorial:ℝ)⁻¹*β^k):ℝ):ℂ)*Complex.I^k * ((x:ℂ)^(2*k)*φ x) := by
    funext x
    unfold imaginaryTaylor
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,mul_pow,pow_mul]
    ring
  rw [he,integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    exact integral_const_mul _ _
  · intro k _
    exact (schwartz_monomial_integrable φ (2*k)).const_mul _
 theorem fresnelCoefficient_norm {b : ℝ} (hb : 0 < b) :
    ‖fresnelCoefficient b‖ = (Real.pi/b)^(1/2:ℝ) := by
  simp [fresnelCoefficient,Complex.norm_exp,Complex.mul_re,
    Complex.norm_real,abs_of_nonneg (Real.rpow_nonneg (div_pos Real.pi_pos hb).le _)]
 theorem quadratic_stationary_expansion {b : ℝ} (hb : 0 < b) (φ : 𝓢(ℝ,ℂ)) (n : ℕ) :
    ‖(∫ x : ℝ, Complex.exp (-((b:ℂ)*Complex.I)*(x:ℂ)^2)*φ x) -
      fresnelCoefficient b * quadraticExpansion φ n b‖ ≤
    (Real.pi/b)^(1/2:ℝ) * ((Real.pi^2/b)^(n+1)/(n.factorial:ℝ)) *
      ∫ ξ : ℝ, ‖ξ‖^(2*(n+1))*‖𝓕⁻ φ ξ‖ := by
  have he : (∫ x, imaginaryTaylor n ((Real.pi^2/b)*x^2)*𝓕⁻ φ x) = quadraticExpansion φ n b := by
    rw [imaginaryTaylor_integral]
    simp only [schwartz_inverse_moment,quadraticExpansion]
  have hex (ξ : ℝ) : Complex.exp (Complex.I*(((2*Real.pi*ξ:ℝ):ℂ)^2/(4*(b:ℂ)))) =
      imaginaryExponential ((Real.pi^2/b)*ξ^2) := by
    unfold imaginaryExponential
    congr 1
    push_cast
    ring
  rw [quadratic_stationary_identity hb φ]
  simp only [hex]
  change ‖fresnelCoefficient b * _ - fresnelCoefficient b * _‖ ≤ _
  rw [← mul_sub,norm_mul,fresnelCoefficient_norm hb,← he]
  have hh := quadratic_taylor_integral_bound (𝓕⁻ φ) n (div_nonneg (sq_nonneg Real.pi) hb.le)
  calc
    _ ≤ (Real.pi/b)^(1/2:ℝ) * (((Real.pi^2/b)^(n+1)/(n.factorial:ℝ)) *
      ∫ ξ : ℝ, ‖ξ‖^(2*(n+1))*‖𝓕⁻ φ ξ‖) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap RealInnerProductSpace
 theorem schwartz_iteratedDeriv_integrable (φ : 𝓢(ℝ,ℂ)) (n : ℕ) :
    Integrable (iteratedDeriv n (φ : ℝ → ℂ)) := by
  apply (φ.integrable_pow_mul_iteratedFDeriv volume 0 n).mono'
    ((φ.smooth ⊤).continuous_iteratedDeriv n (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))).aestronglyMeasurable
  filter_upwards with x
  simp [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
 theorem schwartz_fourier_weighted_pointwise (φ : 𝓢(ℝ,ℂ)) (n : ℕ) (ξ : ℝ) :
    ‖ξ‖^n * ‖𝓕 φ ξ‖ ≤ fourierDerivativeL1 φ n := by
  have he := congrFun (Real.fourier_iteratedDeriv (N := (⊤ : ℕ∞)) (φ.smooth ⊤)
    (fun k _ => schwartz_iteratedDeriv_integrable φ k) (n := n) (by simp)) ξ
  have hh := VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
    (innerₗ ℝ) (iteratedDeriv n (φ : ℝ → ℂ)) ξ
  have hh' : ‖𝓕 (iteratedDeriv n (φ : ℝ → ℂ)) ξ‖ ≤ ∫ x, ‖iteratedDeriv n (φ : ℝ → ℂ) x‖ := by
    simpa using! hh
  rw [he] at hh'
  simp only [norm_smul,norm_pow,norm_mul,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_I,mul_one] at hh'
  have hh'' : (2*Real.pi)^n * (‖ξ‖^n*‖𝓕 φ ξ‖) ≤ ∫ x, ‖iteratedDeriv n (φ : ℝ → ℂ) x‖ := by
    convert hh' using 1
    simp only [mul_pow,Real.norm_eq_abs,SchwartzMap.fourier_coe]
    ring
  exact (le_div_iff₀ (by positivity : 0 < (2*Real.pi)^n)).mpr (by simpa [mul_comm] using hh'')
 theorem schwartz_fourier_moment_bound (φ : 𝓢(ℝ,ℂ)) (n : ℕ) :
    (∫ ξ : ℝ, ‖ξ‖^n*‖𝓕 φ ξ‖) ≤
      (fourierDerivativeL1 φ n + fourierDerivativeL1 φ (n+2)) *
        ∫ ξ : ℝ, (1+ξ^2)⁻¹ := by
  have hi : Integrable (fun ξ : ℝ => ‖ξ‖^n*‖𝓕 φ ξ‖) := (𝓕 φ).integrable_pow_mul volume n
  rw [← integral_const_mul]
  apply integral_mono hi (integrable_inv_one_add_sq.const_mul _) _
  intro ξ
  have h₀ := schwartz_fourier_weighted_pointwise φ n ξ
  have h₂ := schwartz_fourier_weighted_pointwise φ (n+2) ξ
  have hp : 0 < 1+ξ^2 := by positivity
  dsimp only
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ hp).mpr
  have he : ‖ξ‖^(n+2)*‖𝓕 φ ξ‖ = (‖ξ‖^n*‖𝓕 φ ξ‖)*ξ^2 := by
    rw [pow_add,Real.norm_eq_abs,sq_abs]
    ring
  rw [he] at h₂
  nlinarith
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped FourierTransform SchwartzMap
 theorem schwartz_inverse_fourier_moment_bound (φ : 𝓢(ℝ,ℂ)) (n : ℕ) :
    (∫ ξ : ℝ, ‖ξ‖^n*‖𝓕⁻ φ ξ‖) ≤
      (fourierDerivativeL1 φ n + fourierDerivativeL1 φ (n+2)) *
        ∫ ξ : ℝ, (1+ξ^2)⁻¹ := by
  have hpoint (ξ : ℝ) : 𝓕⁻ φ ξ = 𝓕 φ (-ξ) := rfl
  simp_rw [hpoint]
  have he := integral_neg_eq_self (fun ξ : ℝ => ‖ξ‖^n*‖𝓕 φ ξ‖) volume
  simp only [norm_neg] at he
  rw [he]
  exact schwartz_fourier_moment_bound φ n
 theorem quadratic_stationary_expansion_L1 {b : ℝ} (hb : 0 < b) (φ : 𝓢(ℝ,ℂ)) (n : ℕ) :
    ‖(∫ x : ℝ, Complex.exp (-((b:ℂ)*Complex.I)*(x:ℂ)^2)*φ x) -
      fresnelCoefficient b * quadraticExpansion φ n b‖ ≤
    ((Real.pi/b)^(1/2:ℝ) * ((Real.pi^2/b)^(n+1)/(n.factorial:ℝ))) *
      ((fourierDerivativeL1 φ (2*(n+1)) + fourierDerivativeL1 φ (2*(n+1)+2)) *
        ∫ ξ : ℝ, (1+ξ^2)⁻¹) := by
  apply (quadratic_stationary_expansion hb φ n).trans
  apply mul_le_mul_of_nonneg_left (schwartz_inverse_fourier_moment_bound φ (2*(n+1)))
  positivity
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff SchwartzMap
 theorem complex_iteratedDeriv_tsupport (f : ℝ → ℂ) (n : ℕ) :
    tsupport (iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact (tsupport_deriv_subset).trans ih
 theorem compact_derivative_integral_bound (φ : 𝓢(ℝ,ℂ)) {a b C : ℝ}
    (hab : a ≤ b) (hs : tsupport (φ : ℝ → ℂ) ⊆ Icc a b)
    (n : ℕ) (hC : ∀ x, ‖iteratedDeriv n (φ : ℝ → ℂ) x‖ ≤ C) :
    (∫ x : ℝ, ‖iteratedDeriv n (φ : ℝ → ℂ) x‖) ≤ C*(b-a) := by
  have he : (∫ x in Icc a b, ‖iteratedDeriv n (φ : ℝ → ℂ) x‖) =
      ∫ x : ℝ, ‖iteratedDeriv n (φ : ℝ → ℂ) x‖ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    apply norm_eq_zero.mpr
    by_contra hn
    exact hx (hs (complex_iteratedDeriv_tsupport _ n (subset_closure hn)))
  have hh := norm_setIntegral_le_of_norm_le_const_ae (μ := volume)
    (f := fun x : ℝ => ‖iteratedDeriv n (φ : ℝ → ℂ) x‖)
    (s := Icc a b) (C := C) (by simp) (Filter.Eventually.of_forall (fun x => by simpa using hC x))
  rw [he,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))] at hh
  simpa [Real.volume_Icc,Measure.real,ENNReal.toReal_ofReal,sub_nonneg.mpr hab] using hh
 theorem compact_fourierDerivativeL1_bound (φ : 𝓢(ℝ,ℂ)) {a b C D : ℝ}
    (hab : a ≤ b) (hs : tsupport (φ : ℝ → ℂ) ⊆ Icc a b)
    (n : ℕ) (hC : ∀ x, ‖iteratedDeriv n (φ : ℝ → ℂ) x‖ ≤ C*D^n) :
    fourierDerivativeL1 φ n ≤ C*(b-a)*D^n/(2*Real.pi)^n := by
  unfold fourierDerivativeL1
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (C*D^n)*(b-a) := compact_derivative_integral_bound φ hab hs n hC
    _ = _ := by ring
 theorem compact_smooth_to_schwartz {f : ℝ → ℂ} {a b : ℝ}
    (hs : tsupport f ⊆ Icc a b) (hf : ContDiff ℝ ∞ f) :
    ∃ φ : 𝓢(ℝ,ℂ), (φ : ℝ → ℂ) = f := by
  have hc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset isClosed_closure hs
  exact ⟨hc.toSchwartzMap hf,rfl⟩
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped SchwartzMap FourierTransform ContDiff RealInnerProductSpace
 theorem compact_fourier_nonstationary {f : ℝ → ℂ} {a z C D ξ : ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Icc a z) (haz : a ≤ z)
    (hξ : ξ ≠ 0) (n : ℕ) (hC : ∀ x, ‖iteratedDeriv n f x‖ ≤ C*D^n) :
    ‖𝓕 f ξ‖ ≤ C*(z-a)*D^n/((2*Real.pi)^n*‖ξ‖^n) := by
  obtain ⟨φ,hφ⟩ := compact_smooth_to_schwartz hs hf
  have hs' : tsupport (φ : ℝ → ℂ) ⊆ Icc a z := by simpa [hφ] using hs
  have hC' : ∀ x, ‖iteratedDeriv n (φ : ℝ → ℂ) x‖ ≤ C*D^n := by simpa [hφ] using hC
  have hh := (schwartz_fourier_weighted_pointwise φ n ξ).trans
    (compact_fourierDerivativeL1_bound φ haz hs' n hC')
  rw [SchwartzMap.fourier_coe,hφ] at hh
  have hpos : 0 < ‖ξ‖^n := pow_pos (norm_pos_iff.mpr hξ) _
  have hi : ‖𝓕 f ξ‖ ≤ (C*(z-a)*D^n/(2*Real.pi)^n)/‖ξ‖^n :=
    (le_div_iff₀ hpos).mpr (by simpa only [mul_comm (‖𝓕 f ξ‖)] using hh)
  simpa [div_div] using hi
 theorem compact_linear_phase_bound {f : ℝ → ℂ} {a z C D ξ : ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Icc a z) (haz : a ≤ z)
    (hξ : ξ ≠ 0) (n : ℕ) (hC : ∀ x, ‖iteratedDeriv n f x‖ ≤ C*D^n) :
    ‖∫ x : ℝ, Complex.exp (-(2:ℂ)*(Real.pi:ℂ)*Complex.I*(x:ℂ)*(ξ:ℂ))*f x‖ ≤
      C*(z-a)*D^n/((2*Real.pi)^n*‖ξ‖^n) := by
  have he : 𝓕 f ξ = ∫ x : ℝ,
      Complex.exp (-(2:ℂ)*(Real.pi:ℂ)*Complex.I*(x:ℂ)*(ξ:ℂ))*f x := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with x
    simp only [Real.inner_apply, smul_eq_mul]
    push_cast
    congr 2
    ring
  rw [← he]
  exact compact_fourier_nonstationary hf hs haz hξ n hC
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap
theorem plane_schwartz_fourier_weighted (φ : 𝓢(Plane,ℂ)) (n : ℕ)
    (ξ : Plane) (hξ : ξ ≠ 0) :
    (2*Real.pi)^n*‖ξ‖^n*‖𝓕 (φ : Plane → ℂ) ξ‖ ≤
      ∫ x : Plane, ‖iteratedFDeriv ℝ n (φ : Plane → ℂ) x‖ := by
  have hi (j : ℕ) : Integrable (iteratedFDeriv ℝ j (φ : Plane → ℂ)) := by
    apply (φ.integrable_pow_mul_iteratedFDeriv volume 0 j).mono'
      ((φ.smooth ⊤).continuous_iteratedFDeriv (m := j)
        (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))).aestronglyMeasurable
    filter_upwards with x
    simp
  have he := congrFun (Real.fourier_iteratedFDeriv (N := (⊤:ℕ∞))
    (φ.smooth ⊤) (fun j _ => hi j) (n := n) (by simp)) ξ
  have hb : ‖𝓕 (iteratedFDeriv ℝ n (φ : Plane → ℂ)) ξ‖ ≤
      ∫ x : Plane, ‖iteratedFDeriv ℝ n (φ : Plane → ℂ) x‖ := by
    exact VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
      (innerₗ Plane) (iteratedFDeriv ℝ n (φ : Plane → ℂ)) ξ
  let L := VectorFourier.fourierPowSMulRight (-innerSL ℝ) (𝓕 (φ : Plane → ℂ)) ξ n
  have hl : ‖L‖ ≤ ∫ x : Plane, ‖iteratedFDeriv ℝ n (φ : Plane → ℂ) x‖ := by
    simpa only [he] using hb
  have hv := (L.le_opNorm (fun _ => ξ)).trans
    (mul_le_mul_of_nonneg_right hl (by positivity))
  have hinner : innerSL ℝ ξ ξ = ‖ξ‖^2 := real_inner_self_eq_norm_sq ξ
  have hv' : ((2*Real.pi)^n*‖ξ‖^n*‖𝓕 (φ : Plane → ℂ) ξ‖)*‖ξ‖^n ≤
      (∫ x : Plane, ‖iteratedFDeriv ℝ n (φ : Plane → ℂ) x‖)*‖ξ‖^n := by
    simpa [L,VectorFourier.fourierPowSMulRight_apply, norm_smul,
      hinner,Finset.prod_const,
      abs_pow,abs_norm,Real.norm_eq_abs,abs_of_pos Real.pi_pos,
      pow_two,mul_pow,mul_assoc,mul_left_comm,mul_comm] using hv
  exact (mul_le_mul_iff_left₀ (pow_pos (norm_pos_iff.mpr hξ) n)).mp hv'
theorem plane_compact_fourier_bound {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ Metric.closedBall (0:Plane) 8) (n : ℕ) {C D : ℝ}
    (hb : ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C*D^n) (ξ : Plane) (hξ : ξ ≠ 0) :
    ‖𝓕 f ξ‖ ≤ (C*D^n*volume.real (Metric.closedBall (0:Plane) 8))/
      ((2*Real.pi)^n*‖ξ‖^n) := by
  have hc : HasCompactSupport f :=
    (isCompact_closedBall (0:Plane) 8).of_isClosed_subset isClosed_closure hs
  let φ := hc.toSchwartzMap hf
  have hw := plane_schwartz_fourier_weighted φ n ξ hξ
  change (2*Real.pi)^n*‖ξ‖^n*‖𝓕 f ξ‖ ≤ ∫ x, ‖iteratedFDeriv ℝ n f x‖ at hw
  have hz (x : Plane) (hx : x ∉ Metric.closedBall (0:Plane) 8) :
      ‖iteratedFDeriv ℝ n f x‖ = 0 := by
    apply norm_eq_zero.mpr
    apply Function.notMem_support.mp
    intro hm
    exact hx (hs (support_iteratedFDeriv_subset n hm))
  have he := norm_setIntegral_le_of_norm_le_const_ae (μ := volume)
    (f := fun x : Plane => ‖iteratedFDeriv ℝ n f x‖)
    (s := Metric.closedBall (0:Plane) 8) (C := C*D^n)
    (isCompact_closedBall (0:Plane) 8).measure_lt_top
    (Filter.Eventually.of_forall (fun x => by simpa using hb x))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))] at he
  exact (le_div_iff₀ (by positivity : 0 < (2*Real.pi)^n*‖ξ‖^n)).mpr
    (by simpa only [mul_comm (‖𝓕 f ξ‖)] using hw.trans he)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric Filter
open scoped ContDiff Topology SchwartzMap
theorem spatialAnnulusKernel_eq (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) {z : Plane} (hz₁ : δ ≤ ‖z‖) (hz₂ : ‖z‖ ≤ L) :
    spatialAnnulusKernel δ L hδ hL j z = ↑((‖z‖^j)⁻¹) := by
  have hi : spatialInnerBump δ hδ z = 0 :=
    (spatialInnerBump δ hδ).zero_of_le_dist (by simpa [spatialInnerBump] using hz₁)
  have ho : spatialOuterBump L hL z = 1 :=
    (spatialOuterBump L hL).one_of_mem_closedBall (by simpa [spatialOuterBump] using hz₂)
  simp [spatialAnnulusKernel, hi, ho]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate
theorem spatialFourierCost_nonneg (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : 0 ≤ spatialFourierCost δ L hδ hL j :=
  integral_nonneg (fun _ => norm_nonneg _)
theorem spatialFourierPhase_continuous (s : ℝ) :
    Continuous (fun z : Plane × Plane => spatialFourierPhase s z.1 z.2) := by
  unfold spatialFourierPhase
  fun_prop
theorem spatialFourierPhase_norm (s : ℝ) (ξ x : Plane) :
    ‖spatialFourierPhase s ξ x‖ = 1 := by
  simp [spatialFourierPhase, Complex.norm_exp, Complex.mul_re]
theorem spatialFourierPhase_sub (s : ℝ) (ξ x y : Plane) :
    spatialFourierPhase s ξ x * conj (spatialFourierPhase s ξ y) =
      Complex.exp (↑(2*Real.pi*inner ℝ ξ (s⁻¹ • (x-y)))*Complex.I) := by
  simp only [spatialFourierPhase, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add, smul_sub,
    inner_sub_right, mul_sub, Complex.ofReal_sub]
  congr 1
  ring
theorem spatialFourierCoeff_integrable (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : Integrable (spatialFourierCoeff δ L hδ hL j) :=
  (spatialFourierCoeff δ L hδ hL j).integrable
theorem spatialFourierSeparation (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) (s : ℝ) (x y : Plane) :
    (∫ ξ, spatialFourierCoeff δ L hδ hL j ξ *
      (spatialFourierPhase s ξ x * conj (spatialFourierPhase s ξ y))) =
      spatialAnnulusKernel δ L hδ hL j (s⁻¹ • (x-y)) := by
  have he := congrArg (fun f : 𝓢(Plane, ℂ) => f (s⁻¹ • (x-y)))
    (show (𝓕⁻ (𝓕 (spatialAnnulusSchwartz δ L hδ hL j) : 𝓢(Plane, ℂ)) :
      𝓢(Plane, ℂ)) = spatialAnnulusSchwartz δ L hδ hL j from
      FourierTransform.fourierInv_fourier_eq _)
  simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', smul_eq_mul] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with ξ
  rw [spatialFourierPhase_sub]
  exact mul_comm _ _
theorem spatialInverseDistance_separation (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) {s : ℝ} (hs : 0 < s) {x y : Plane}
    (hd₁ : δ ≤ dist x y / s) (hd₂ : dist x y / s ≤ L) :
    (↑((dist x y / s)^j)⁻¹ : ℂ) =
      ∫ ξ, spatialFourierCoeff δ L hδ hL j ξ *
        (spatialFourierPhase s ξ x * conj (spatialFourierPhase s ξ y)) := by
  have hn : ‖s⁻¹ • (x-y)‖ = dist x y / s := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, dist_eq_norm, div_eq_inv_mul]
  rw [spatialFourierSeparation, spatialAnnulusKernel_eq δ L hδ hL j
    (by rwa [hn]) (by rwa [hn]), hn, Complex.ofReal_inv]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Filter
theorem weighted_integral_square {α : Type} [MeasurableSpace α] (μ : Measure α)
    (w f : α → ℝ) (hw : ∀ x, 0 ≤ w x) (hiw : Integrable w μ)
    (hif : Integrable (fun x => w x * f x) μ)
    (hif₂ : Integrable (fun x => w x * (f x)^2) μ) :
    (∫ x, w x * f x ∂μ)^2 ≤ (∫ x, w x ∂μ) * (∫ x, w x * (f x)^2 ∂μ) := by
  let W := ∫ x, w x ∂μ
  let V := ∫ x, w x * f x ∂μ
  let U := ∫ x, w x * (f x)^2 ∂μ
  have hW : 0 ≤ W := integral_nonneg hw
  by_cases hz : W = 0
  · have hwz : w =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hw hiw).mp hz
    have hvz : V = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hwz] with x hx
      simp [hx]
    change V^2 ≤ W*U
    simp [hvz,hz]
  · have hWp : 0 < W := lt_of_le_of_ne hW (Ne.symm hz)
    have hn : 0 ≤ ∫ x, w x * (f x - V/W)^2 ∂μ :=
      integral_nonneg (fun x => mul_nonneg (hw x) (sq_nonneg _))
    have he (x : α) : w x * (f x - V/W)^2 =
        w x*(f x)^2 - (2*(V/W))*(w x*f x) + (V/W)^2*w x := by ring
    simp_rw [he] at hn
    have hiSub : Integrable (fun x => w x*(f x)^2 - (2*(V/W))*(w x*f x)) μ :=
      hif₂.sub (hif.const_mul (2*(V/W)))
    rw [integral_add hiSub (hiw.const_mul ((V/W)^2)),
      integral_sub hif₂ (hif.const_mul (2*(V/W))), integral_const_mul, integral_const_mul] at hn
    change 0 ≤ U - (2*(V/W))*V + (V/W)^2*W at hn
    have hc : U - (2*(V/W))*V + (V/W)^2*W = U - V^2/W := by
      field_simp
      ring
    rw [hc] at hn
    change V^2 ≤ W*U
    have hh := (div_le_iff₀ hWp).mp (show V^2/W ≤ U by linarith)
    nlinarith
theorem norm_integral_coeff_square {α : Type} [MeasurableSpace α] (μ : Measure α)
    (c F : α → ℂ) (hic : Integrable c μ)
    (hi₁ : Integrable (fun x => ‖c x‖ * ‖F x‖) μ)
    (hi₂ : Integrable (fun x => ‖c x‖ * ‖F x‖^2) μ) :
    ‖∫ x, c x * F x ∂μ‖^2 ≤
      (∫ x, ‖c x‖ ∂μ) * (∫ x, ‖c x‖ * ‖F x‖^2 ∂μ) := by
  have hn : ‖∫ x, c x * F x ∂μ‖ ≤ ∫ x, ‖c x‖ * ‖F x‖ ∂μ := by
    simpa only [norm_mul] using norm_integral_le_integral_norm (fun x => c x * F x)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (weighted_integral_square μ (fun x => ‖c x‖) (fun x => ‖F x‖)
      (fun x => norm_nonneg _) hic.norm hi₁ hi₂)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal FourierTransform RealInnerProductSpace
variable {d : ℕ}
theorem sourceFourier_phase (μ : Measure (Space d)) (v : Space d) :
    PlanarFalconer.sourceFourier μ v = ∫ x, euclideanFourierPhase v x ∂μ := by
  simp only [PlanarFalconer.sourceFourier,charFun_apply,inner_smul_right,euclideanFourierPhase]
theorem shifted_gaussian_fourier (v x : Space d) :
    𝓕 (fun u : Space d => (Real.exp (-2*‖u-v‖^2):ℂ)) x =
      euclideanFourierPhase v x*
        (((Real.pi/2)^((d:ℝ)/2)*Real.exp (-(Real.pi^2/2)*‖x‖^2):ℝ):ℂ) := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    (volume : Measure (Space d)) (innerₗ (Space d))
    (fun u : Space d => (Real.exp (-2*‖u‖^2):ℂ)) (-v)) x
  change 𝓕 (fun u : Space d => (Real.exp (-2*‖u+(-v)‖^2):ℂ)) x =
    Real.fourierChar (inner ℝ (-v) x) •
      𝓕 (fun u : Space d => (Real.exp (-2*‖u‖^2):ℂ)) x at h
  rw [PlanarFalconer.source_gaussian_fourier (by norm_num : (0:ℝ) < 2)] at h
  have hp : (Real.fourierChar (inner ℝ (-v) x) : ℂ) = euclideanFourierPhase v x := by
    rw [Real.fourierChar_apply,euclideanFourierPhase,inner_neg_left,real_inner_comm x v]
    congr 1
    push_cast
    ring
  have hd : Module.finrank ℝ (Space d) = d := by simp [Space]
  simpa only [hd,sub_eq_add_neg,Circle.smul_def,smul_eq_mul,hp] using h
theorem gaussian_convolution_identity (β : Measure (Space d)) [IsFiniteMeasure β]
    (v : Space d) :
    (∫ u : Space d, (Real.exp (-2*‖u-v‖^2):ℂ)*PlanarFalconer.sourceFourier β u) =
      (((Real.pi/2:ℝ)^((d:ℝ)/2):ℝ):ℂ)*
        ∫ x, (Real.exp (-(Real.pi^2/2)*‖x‖^2):ℂ)*euclideanFourierPhase v x ∂β := by
  have hi : Integrable (fun u : Space d => (Real.exp (-2*‖u-v‖^2):ℂ)) :=
    ((PlanarFalconer.gaussian_lebesgue_integrable (V := Space d) (by norm_num : (0:ℝ)<2)).comp_sub_right v).ofReal
  rw [PlanarFalconer.sourceFourier_integral_swap β _ hi]
  simp only [shifted_gaussian_fourier,Complex.ofReal_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal FourierTransform
variable {d : ℕ}
theorem gaussianLebesgue_sourceFourier (v : Space d) :
    PlanarFalconer.sourceFourier (gaussianLebesgue d) v =
      (((2*Real.pi)^((d:ℝ)/2)*Real.exp (-(2*Real.pi^2)*‖v‖^2):ℝ):ℂ) := by
  have he : PlanarFalconer.sourceFourier (gaussianLebesgue d) v =
      𝓕 (fun x : Space d => (Real.exp (-(1/2:ℝ)*‖x‖^2):ℂ)) v := by
    rw [sourceFourier_phase,gaussianLebesgue,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with x
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,Complex.real_smul]
    simp only [euclideanFourierPhase,smul_eq_mul]
    rw [mul_comm]
    congr 2
    ring_nf
  rw [he,PlanarFalconer.source_gaussian_fourier (by norm_num : (0:ℝ) < 1/2)]
  simp only [Space,finrank_euclideanSpace,Fintype.card_fin]
  congr 1
  congr 1 <;> ring_nf
theorem normalizedGaussianLebesgue_sourceFourier (v : Space d) :
    PlanarFalconer.sourceFourier (normalizedGaussianLebesgue d) v =
      (Real.exp (-(2*Real.pi^2)*‖v‖^2):ℂ) := by
  have hpos : 0 < (2*Real.pi)^((d:ℝ)/2) := by positivity
  rw [PlanarFalconer.sourceFourier,charFun_apply,normalizedGaussianLebesgue,integral_smul_measure]
  change (ENNReal.ofReal (gaussianVolumeNormalization d)).toReal •
    PlanarFalconer.sourceFourier (gaussianLebesgue d) v = _
  rw [ENNReal.toReal_ofReal (by unfold gaussianVolumeNormalization; positivity),
    gaussianLebesgue_sourceFourier,Complex.real_smul]
  unfold gaussianVolumeNormalization
  push_cast
  rw [← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hpos.ne'),one_mul]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d : ℕ}
theorem gaussian_frequency_scale (t : Space d) :
    2*Real.pi^2*‖((-(2*Real.pi))⁻¹) • t‖^2 = ‖t‖^2/2 := by
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp
theorem normalizedGaussianLebesgue_eq_standard :
    normalizedGaussianLebesgue d = stdGaussian (Space d) := by
  apply Measure.ext_of_charFun
  ext t
  let v : Space d := ((-(2*Real.pi))⁻¹) • t
  have he : (-(2*Real.pi)) • v = t := by
    dsimp [v]
    rw [smul_smul,mul_inv_cancel₀
      (neg_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero)),one_smul]
  have hh := normalizedGaussianLebesgue_sourceFourier v
  change charFun (normalizedGaussianLebesgue d) ((-(2*Real.pi)) • v) = _ at hh
  rw [he] at hh
  rw [hh,charFun_stdGaussian]
  dsimp [v]
  have hs := gaussian_frequency_scale t
  rw [show -(2*Real.pi^2)*‖((-(2*Real.pi))⁻¹) • t‖^2 = -‖t‖^2/2 by linarith]
  simp only [Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_pow,
    Complex.ofReal_ofNat]
theorem gaussianLebesgue_le_volume : gaussianLebesgue d ≤ (volume : Measure (Space d)) := by
  calc
    _ ≤ (volume : Measure (Space d)).withDensity (fun _ => (1:ℝ≥0∞)) := by
      apply withDensity_mono
      filter_upwards with x
      have he : Real.exp (-(1/2:ℝ)*‖x‖^2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal he
    _ = _ := by rw [withDensity_const,one_smul]
theorem standard_gaussian_le_volume : stdGaussian (Space d) ≤
    ENNReal.ofReal (gaussianVolumeNormalization d) • (volume : Measure (Space d)) := by
  rw [← normalizedGaussianLebesgue_eq_standard]
  unfold normalizedGaussianLebesgue
  gcongr
  exact gaussianLebesgue_le_volume
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {j : ℕ}
theorem coordinateBox_measurable (r : ℝ) : MeasurableSet (coordinateBox j r) := by
  simp only [coordinateBox,ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_le (by fun_prop) measurable_const
theorem coordinateBox_volume {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (Space j)) (coordinateBox j r) = ENNReal.ofReal ((2*r)^j) := by
  rw [← (PiLp.volume_preserving_toLp (Fin j)).measure_preimage
    (coordinateBox_measurable r).nullMeasurableSet]
  have he : (@WithLp.toLp 2 (Fin j → ℝ)) ⁻¹' coordinateBox j r =
      Set.pi univ (fun _ : Fin j => Icc (-r) r) := by
    ext x
    simp [coordinateBox,abs_le,Pi.le_def,forall_and]
  rw [he,volume_pi_pi]
  simp only [Real.volume_Icc,sub_neg_eq_add,← two_mul,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,← ENNReal.ofReal_pow (by positivity : 0 ≤ 2*r)]
theorem gaussian_linear_bands (L : Space j →L[ℝ] Space j)
    (hL : LinearMap.det (L : Space j →ₗ[ℝ] Space j) ≠ 0)
    {r : ℝ} (hr : 0 ≤ r) :
    stdGaussian (Space j) {x | ∀ i, |L x i| ≤ r} ≤
      ENNReal.ofReal (gaussianVolumeNormalization j*
        |(LinearMap.det (L : Space j →ₗ[ℝ] Space j))⁻¹| * (2*r)^j) := by
  have hc : 0 ≤ gaussianVolumeNormalization j := by unfold gaussianVolumeNormalization; positivity
  calc
    _ ≤ (ENNReal.ofReal (gaussianVolumeNormalization j) • (volume : Measure (Space j)))
        (L ⁻¹' coordinateBox j r) := standard_gaussian_le_volume _
    _ = _ := by
      rw [Measure.smul_apply,smul_eq_mul,Measure.addHaar_preimage_continuousLinearMap volume hL,
        coordinateBox_volume hr,← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by unfold gaussianVolumeNormalization; positivity)]
      congr 1
      ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d : ℕ}
theorem gaussian_orthogonal_inner_independent (u v : Space d) (huv : inner ℝ u v = 0) :
    IndepFun (fun x : Space d => inner ℝ u x) (fun x : Space d => inner ℝ v x)
      (stdGaussian (Space d)) := by
  have hpair : HasGaussianLaw (fun x : Space d => (inner ℝ u x,inner ℝ v x))
      (stdGaussian (Space d)) :=
    IsGaussian.hasGaussianLaw_id.map_fun ((innerSL ℝ u).prod (innerSL ℝ v))
  apply hpair.indepFun_of_covariance_eq_zero
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,covarianceBilin_stdGaussian,
    innerSL_apply_apply,huv]
theorem gaussian_orthogonal_pair_band {u v : Space d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    stdGaussian (Space d) {x | |inner ℝ u x| ≤ r ∧ |inner ℝ v x| ≤ s} ≤
      ENNReal.ofReal (gaussianBandConstant^2*r*s) := by
  have hi := gaussian_orthogonal_inner_independent u v huv
  have he := hi.measure_inter_preimage_eq_mul (Icc (-r) r) (Icc (-s) s)
    measurableSet_Icc measurableSet_Icc
  have hsets (w : Space d) (t : ℝ) :
      (fun x : Space d => inner ℝ w x) ⁻¹' Icc (-t) t = {x | |inner ℝ w x| ≤ t} := by
    ext x
    simp only [mem_preimage,mem_Icc,mem_ofPred_eq,abs_le]
  rw [hsets,hsets] at he
  change stdGaussian (Space d) ({x | |inner ℝ u x| ≤ r} ∩ {x | |inner ℝ v x| ≤ s}) ≤ _
  rw [he]
  calc
    _ ≤ ENNReal.ofReal (gaussianBandConstant*r)*ENNReal.ofReal (gaussianBandConstant*s) :=
      mul_le_mul' (gaussian_unit_inner_band hu hr) (gaussian_unit_inner_band hv hs)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg gaussianBandConstant_pos.le hr)]
      congr 1
      ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory Set Metric
open scoped ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem perpendicularPart_smul (w v : E) (a : ℝ) :
    perpendicularPart w (a • v) = a • perpendicularPart w v := by
  simp only [perpendicularPart,inner_smul_right,smul_sub,smul_smul]
theorem norm_perpendicularPart_sq {w : E} (hw : ‖w‖ = 1) (v : E) :
    ‖perpendicularPart w v‖^2 = ‖v‖^2-(inner ℝ w v)^2 := by
  have h := norm_sub_sq_real v (inner ℝ w v • w)
  rw [real_inner_smul_right,real_inner_comm v w,norm_smul,hw,
    mul_one,Real.norm_eq_abs,sq_abs] at h
  dsimp only [perpendicularPart]
  rw [real_inner_comm v w]
  nlinarith
theorem unit_close_of_perpendicular {w u : E} (hw : ‖w‖ = 1) (hu : ‖u‖ = 1)
    (hinner : 0 ≤ inner ℝ w u) :
    ‖w-u‖ ≤ 2*‖perpendicularPart w u‖ := by
  have hsq := norm_sub_sq_real w u
  have hp := norm_perpendicularPart_sq hw u
  have ha : inner ℝ w u ≤ 1 := by
    have h := (le_abs_self (inner ℝ w u)).trans (abs_real_inner_le_norm w u)
    simpa only [hw,hu,mul_one] using h
  rw [hw,hu] at hsq
  rw [hu] at hp
  have hprod := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 4*inner ℝ w u+2 by linarith)
  nlinarith [norm_nonneg (w-u),norm_nonneg (perpendicularPart w u)]
theorem perpendicular_direction_two_caps {w v : E} (hw : ‖w‖ = 1)
    (hv : v ≠ 0) {W : ℝ} (htube : ‖perpendicularPart w v‖ ≤ W) :
    ‖w-‖v‖⁻¹ • v‖ ≤ 2*W/‖v‖ ∨ ‖w-(-‖v‖⁻¹ • v)‖ ≤ 2*W/‖v‖ := by
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hvp),inv_mul_cancel₀ hvp.ne']
  have hpu : ‖perpendicularPart w u‖ ≤ W/‖v‖ := by
    dsimp [u]
    rw [perpendicularPart_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hvp)]
    simpa only [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_left htube (inv_nonneg.mpr hvp.le)
  have hscale : 2*‖perpendicularPart w u‖ ≤ 2*W/‖v‖ := by
    calc
      _ ≤ 2*(W/‖v‖) := mul_le_mul_of_nonneg_left hpu (by norm_num)
      _ = _ := by ring
  rcases le_total 0 (inner ℝ w u) with hi | hi
  · exact Or.inl ((unit_close_of_perpendicular hw hu hi).trans hscale)
  · have hneg : perpendicularPart w (-u) = -perpendicularPart w u := by
      simp only [perpendicularPart,inner_neg_right,neg_smul]
      abel
    have hh := unit_close_of_perpendicular hw (by simpa only [norm_neg] using hu)
      (show 0 ≤ inner ℝ w (-u) by rw [inner_neg_right]; linarith)
    rw [hneg,norm_neg] at hh
    right
    simpa only [u,neg_smul] using hh.trans hscale
theorem perpendicular_direction_measure {d : ℕ} (ν : Measure (Sphere d))
    {v : Space d} (hv : v ≠ 0) {W L s : ℝ} (hW : 0 < W)
    (hball : ∀ x : Space d, ν {w : Sphere d | dist (w:Space d) x < 3*W/‖v‖} ≤
      ENNReal.ofReal (L*(3*W/‖v‖)^s)) :
    ν {w : Sphere d | ‖perpendicularPart (w:Space d) v‖ ≤ W} ≤
      2*ENNReal.ofReal (L*(3*W/‖v‖)^s) := by
  let u := ‖v‖⁻¹ • v
  have hsmall : 2*W/‖v‖ < 3*W/‖v‖ := by
    apply (div_lt_div_iff_of_pos_right (norm_pos_iff.mpr hv)).mpr
    linarith
  have hsub : {w : Sphere d | ‖perpendicularPart (w:Space d) v‖ ≤ W} ⊆
      {w : Sphere d | dist (w:Space d) u < 3*W/‖v‖} ∪
      {w : Sphere d | dist (w:Space d) (-u) < 3*W/‖v‖} := by
    intro w hw
    rcases perpendicular_direction_two_caps (sphere_norm w) hv hw with h | h
    · exact Or.inl (by simpa only [Set.mem_ofPred_eq,dist_eq_norm,u] using h.trans_lt hsmall)
    · exact Or.inr (by simpa only [Set.mem_ofPred_eq,dist_eq_norm,u,neg_smul] using h.trans_lt hsmall)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add (hball u) (hball (-u))).trans_eq (by ring)))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem perpendicular_normalize_orthogonal {u v : Space d} (hu : ‖u‖ = 1) :
    inner ℝ u (normalize (perpendicularPart u v)) = 0 := by
  simp [NormedSpace.normalize,perpendicularPart,inner_sub_right,inner_smul_right,
    hu]
theorem two_band_perpendicular_coordinate {u v x : Space d}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {r : ℝ} (_hr : 0 ≤ r)
    (hux : |inner ℝ u x| ≤ r) (hvx : |inner ℝ v x| ≤ r)
    (hne : perpendicularPart u v ≠ 0) :
    |inner ℝ (normalize (perpendicularPart u v)) x| ≤ 2*r/‖perpendicularPart u v‖ := by
  have huv : |inner ℝ u v| ≤ 1 := by
    simpa only [hu,hv,mul_one] using abs_real_inner_le_norm u v
  have hinner : |inner ℝ (perpendicularPart u v) x| ≤ 2*r := by
    rw [perpendicularPart,inner_sub_left,real_inner_smul_left]
    calc
      _ ≤ |inner ℝ v x|+|inner ℝ u v*inner ℝ u x| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (inner ℝ v x) (inner ℝ u v*inner ℝ u x)
      _ ≤ r+1*r := add_le_add hvx (by rw [abs_mul]; exact mul_le_mul huv hux (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  rw [NormedSpace.normalize,real_inner_smul_left,abs_mul,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne))]
  simpa only [div_eq_mul_inv,mul_comm] using
    mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr (norm_nonneg (perpendicularPart u v)))
theorem gaussian_two_band_nondegenerate {u v : Space d}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 ≤ r)
    (hne : perpendicularPart u v ≠ 0) :
    stdGaussian (Space d) {x | |inner ℝ u x| ≤ r ∧ |inner ℝ v x| ≤ r} ≤
      ENNReal.ofReal (2*gaussianBandConstant^2*r^2/‖perpendicularPart u v‖) := by
  have hsub : {x : Space d | |inner ℝ u x| ≤ r ∧ |inner ℝ v x| ≤ r} ⊆
      {x : Space d | |inner ℝ u x| ≤ r ∧
        |inner ℝ (normalize (perpendicularPart u v)) x| ≤ 2*r/‖perpendicularPart u v‖} := by
    rintro x ⟨hx,hx'⟩
    exact ⟨hx,two_band_perpendicular_coordinate hu hv hr hx hx' hne⟩
  apply (measure_mono hsub).trans
  have h := gaussian_orthogonal_pair_band hu (norm_normalize hne)
    (perpendicular_normalize_orthogonal hu) hr (by positivity : 0 ≤ 2*r/‖perpendicularPart u v‖)
  convert h using 1
  congr 1
  ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d : ℕ}
theorem gaussianPairBandConstant_pos : 0 < gaussianPairBandConstant := by
  unfold gaussianPairBandConstant
  have := gaussianBandConstant_pos
  positivity
theorem gaussian_two_band {u v : Space d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {r : ℝ} (hr : 0 < r) :
    stdGaussian (Space d) {x | |inner ℝ u x| ≤ r ∧ |inner ℝ v x| ≤ r} ≤
      ENNReal.ofReal (gaussianPairBandConstant*r^2/(‖perpendicularPart u v‖+r)) := by
  let C := gaussianBandConstant
  let q := ‖perpendicularPart u v‖
  have hC : 0 < C := gaussianBandConstant_pos
  have hq₀ : 0 ≤ q := norm_nonneg _
  have hden : 0 < q+r := by positivity
  have hsub : {x : Space d | |inner ℝ u x| ≤ r ∧ |inner ℝ v x| ≤ r} ⊆
      {x : Space d | |inner ℝ u x| ≤ r} := fun _ hx => hx.1
  by_cases hqr : q ≤ r
  · apply ((measure_mono hsub).trans (gaussian_unit_inner_band hu hr.le)).trans
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ hden).mpr
    calc
      C*r*(q+r) ≤ C*r*(2*r) := by gcongr; linarith
      _ = (2*C)*r^2 := by ring
      _ ≤ gaussianPairBandConstant*r^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        dsimp [gaussianPairBandConstant,C]
        nlinarith [sq_nonneg gaussianBandConstant]
  · have hqp : 0 < q := hr.trans (lt_of_not_ge hqr)
    have hne : perpendicularPart u v ≠ 0 := norm_pos_iff.mp hqp
    apply (gaussian_two_band_nondegenerate hu hv hr.le hne).trans
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_iff₀ hqp hden).mpr
    calc
      (2*C^2*r^2)*(q+r) ≤ (2*C^2*r^2)*(2*q) := by gcongr; linarith
      _ = (4*C^2)*r^2*q := by ring
      _ ≤ gaussianPairBandConstant*r^2*q := by
        gcongr
        dsimp [gaussianPairBandConstant,C]
        linarith [gaussianBandConstant_pos]
theorem gaussian_two_band_projective_chart {u v : Space d}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : 0 ≤ inner ℝ u v)
    {r : ℝ} (hr : 0 < r) :
    stdGaussian (Space d) {x | |inner ℝ u x| ≤ r ∧ |inner ℝ v x| ≤ r} ≤
      ENNReal.ofReal (2*gaussianPairBandConstant*r^2/(dist u v+r)) := by
  apply (gaussian_two_band hu hv hr).trans
  apply ENNReal.ofReal_le_ofReal
  have hh := unit_close_of_perpendicular hu hv huv
  have hp : 0 < dist u v+r := by positivity
  have hq : 0 < ‖perpendicularPart u v‖+r := by positivity
  apply (div_le_div_iff₀ hq hp).mpr
  have hc : 0 ≤ gaussianPairBandConstant*r^2 :=
    mul_nonneg gaussianPairBandConstant_pos.le (sq_nonneg _)
  calc
    _ ≤ (gaussianPairBandConstant*r^2)*(2*(‖perpendicularPart u v‖+r)) := by
      apply mul_le_mul_of_nonneg_left _ hc
      rw [dist_eq_norm]
      linarith
    _ = _ := by ring
end Falconer
end OAI
end

theorem _falc_cut_1_proved : FalcCut1 := {
  t0 := OAI.Falconer.Regularization.profileDrop_nonneg
  t1 := OAI.Falconer.Regularization.sourceClass_conditional_frostman
  t2 := OAI.Falconer.angular_profile_power_sum
  t3 := OAI.Falconer.chartDensityKernel_derivatives
  t4 := OAI.Falconer.chartDensityKernel_smooth
  t5 := OAI.Falconer.chartLineKernel_derivatives
  t6 := OAI.Falconer.chartLineKernel_smooth
  t7 := OAI.Falconer.chartLineLinearKernel_derivatives
  t8 := OAI.Falconer.coordinateBox_measurable
  t9 := OAI.Falconer.coordinateBox_volume
  t10 := OAI.Falconer.directionSliceBand_normalize_error
  t11 := OAI.Falconer.directionSliceBand_projection_lower
  t12 := OAI.Falconer.dyadic_polynomial_loss
  t13 := OAI.Falconer.dyadic_rpow_change_base
  t14 := OAI.Falconer.exists_assembly_entry
  t15 := OAI.Falconer.gaussianBallConstant_nonneg
  t16 := OAI.Falconer.gaussianBandConstant_pos
  t17 := OAI.Falconer.gaussianPairBandConstant_pos
  t18 := OAI.Falconer.gaussian_convolution_identity
  t19 := OAI.Falconer.gaussian_energy_bound
  t20 := OAI.Falconer.gaussian_linear_bands
  t21 := OAI.Falconer.gaussian_localized_mass
  t22 := OAI.Falconer.gaussian_orthogonal_projection
  t23 := OAI.Falconer.gaussian_two_band
  t24 := OAI.Falconer.gaussian_two_band_nondegenerate
  t25 := OAI.Falconer.gaussian_two_band_projective_chart
  t26 := OAI.Falconer.gaussian_unit_inner_band
  t27 := OAI.Falconer.gnomonicChart_continuous
  t28 := OAI.Falconer.gnomonicChart_coordinate_ratio
  t29 := OAI.Falconer.gnomonicChart_injective
  t30 := OAI.Falconer.gnomonicChart_mem_hemisphere
  t31 := OAI.Falconer.gnomonicChart_succ
  t32 := OAI.Falconer.gnomonicChart_zero
  t33 := OAI.Falconer.gnomonicDensity_continuous
  t34 := OAI.Falconer.gnomonicDensity_pos
  t35 := OAI.Falconer.gnomonic_tripleGram
  t36 := OAI.Falconer.longitudinal_failure_nonstationary
  t37 := OAI.Falconer.norm_perpendicularPart_sq
  t38 := OAI.Falconer.normalizeToSphere_coe_of_ne
  t39 := OAI.Falconer.normalizeToSphere_measurable
  t40 := OAI.Falconer.normalize_map_radial
  t41 := OAI.Falconer.normalizedGaussianLebesgue_eq_standard
  t42 := OAI.Falconer.normalized_projection_dist_le
  t43 := OAI.Falconer.northLift_continuous
  t44 := OAI.Falconer.northLift_inner
  t45 := OAI.Falconer.northLift_tripleGram_lower
  t46 := OAI.Falconer.perpendicularPart_smul
  t47 := OAI.Falconer.perpendicular_direction_measure
  t48 := OAI.Falconer.perpendicular_direction_two_caps
  t49 := OAI.Falconer.perpendicular_failure_chart_nonstationary
  t50 := OAI.Falconer.planar_separated_subset_at
  t51 := OAI.Falconer.sourceFourier_phase
  t52 := OAI.Falconer.sphereMap_measurePreserving
  t53 := OAI.Falconer.sphere_integral_rotation
  t54 := OAI.Falconer.squashed_pencil_configuration
  t55 := OAI.Falconer.tangent_chart_nonzero
  t56 := OAI.Falconer.tangent_line_norm_sq
  t57 := OAI.Falconer.tangent_line_phase_derivatives
  t58 := OAI.Falconer.tangent_line_phase_smooth
  t59 := OAI.Falconer.thin_pencils_to_scale
  t60 := OAI.Falconer.tripleGram_nonnegative
  t61 := OAI.Falconer.uniform_centered_planar_incidence
  t62 := OAI.Falconer.unit_close_of_perpendicular
  t63 := OAI.Falconer.unit_entry_inverse_bound
  t64 := OAI.PlanarFalconer.DyadicSquare.center_mem
  t65 := OAI.PlanarFalconer.DyadicSquare.descendant_append
  t66 := OAI.PlanarFalconer.DyadicSquare.descendant_subset_take
  t67 := OAI.PlanarFalconer.RegularizedProfileData.adjusted
  t68 := OAI.PlanarFalconer.RegularizedProfileData.affine
  t69 := OAI.PlanarFalconer.RegularizedProfileData.cells
  t70 := OAI.PlanarFalconer.RegularizedProfileData.continuous
  t71 := OAI.PlanarFalconer.RegularizedProfileData.envelope
  t72 := OAI.PlanarFalconer.RegularizedProfileData.packing
  t73 := OAI.PlanarFalconer.RegularizedProfileData.probability
  t74 := OAI.PlanarFalconer.RegularizedProfileData.slope
  t75 := OAI.PlanarFalconer.RegularizedProfileData.zero
  t76 := OAI.PlanarFalconer.abs_sourceProjection
  t77 := OAI.PlanarFalconer.actual_angular_regularization
  t78 := OAI.PlanarFalconer.ae_occupied_anchor
  t79 := OAI.PlanarFalconer.angularEnergyConstant_lt_top
  t80 := OAI.PlanarFalconer.branch_cost_bound
  t81 := OAI.PlanarFalconer.circleTestMask_comp
  t82 := OAI.PlanarFalconer.circleTestMask_eq_one
  t83 := OAI.PlanarFalconer.circleTestMask_failure_le
  t84 := OAI.PlanarFalconer.compact_derivative_integral_bound
  t85 := OAI.PlanarFalconer.compact_fourierDerivativeL1_bound
  t86 := OAI.PlanarFalconer.compact_linear_phase_bound
  t87 := OAI.PlanarFalconer.compact_smooth_to_schwartz
  t88 := OAI.PlanarFalconer.complex_iteratedDeriv_tsupport
  t89 := OAI.PlanarFalconer.continuous_integral_Lp_of_le
  t90 := OAI.PlanarFalconer.continuous_sourceDirection
  t91 := OAI.PlanarFalconer.continuous_sourceUnitDirection
  t92 := OAI.PlanarFalconer.density_energy_of_diameter
  t93 := OAI.PlanarFalconer.descriptorAngleMask_contDiff
  t94 := OAI.PlanarFalconer.descriptorGoodSet_antipodal
  t95 := OAI.PlanarFalconer.descriptorGoodSet_exceptional
  t96 := OAI.PlanarFalconer.descriptorListMask_antipodal
  t97 := OAI.PlanarFalconer.descriptorListMask_bounds
  t98 := OAI.PlanarFalconer.differenceEnergyMeasure_mass
  t99 := OAI.PlanarFalconer.dyadic_scaled_ball_card_le
  t100 := OAI.PlanarFalconer.energyScale_pos
  t101 := OAI.PlanarFalconer.energy_scale_identity
  t102 := OAI.PlanarFalconer.entry_depth_bounds
  t103 := OAI.PlanarFalconer.exists_bounded_normalized_dual_density
  t104 := OAI.PlanarFalconer.exists_distinct_support_points
  t105 := OAI.PlanarFalconer.exists_dyadic_scale
  t106 := OAI.PlanarFalconer.exists_frostman_above_one
  t107 := OAI.PlanarFalconer.exists_normalized_dual_density
  t108 := OAI.PlanarFalconer.finiteMeasure_normalized_density
  t109 := OAI.PlanarFalconer.fixed_constant_absorbed
  t110 := OAI.PlanarFalconer.fixed_linear_subpower
  t111 := OAI.PlanarFalconer.gaussian_lebesgue_integrable
  t112 := OAI.PlanarFalconer.gaussian_lebesgue_square
  t113 := OAI.PlanarFalconer.gaussian_sourceFourier_integrable
  t114 := OAI.PlanarFalconer.graph_product_strip
  t115 := OAI.PlanarFalconer.height_nonneg
  t116 := OAI.PlanarFalconer.imaginaryExponential_derivative_norm
  t117 := OAI.PlanarFalconer.imaginaryExponential_taylor_bound
  t118 := OAI.PlanarFalconer.inheritedCircleSymbol_comp
  t119 := OAI.PlanarFalconer.inheritedCircleSymbol_contDiff
  t120 := OAI.PlanarFalconer.inheritedCircleSymbol_derivative_norm
  t121 := OAI.PlanarFalconer.inheritedMaskProduct_periodic
  t122 := OAI.PlanarFalconer.inheritedMaskProduct_support
  t123 := OAI.PlanarFalconer.inheritedMaskProduct_zero_bound
  t124 := OAI.PlanarFalconer.inherited_transform_drop_enorm
  t125 := OAI.PlanarFalconer.intervalMin_attained
  t126 := OAI.PlanarFalconer.intervalMin_le
  t127 := OAI.PlanarFalconer.iteratedDeriv_ofReal
  t128 := OAI.PlanarFalconer.iteratedDeriv_tsupport
  t129 := OAI.PlanarFalconer.last_crossing_tail
  t130 := OAI.PlanarFalconer.measurable_descriptorGoodSet
  t131 := OAI.PlanarFalconer.measurable_descriptorListMask
  t132 := OAI.PlanarFalconer.measurable_projectedDensity
  t133 := OAI.PlanarFalconer.measurable_sourceAngle
  t134 := OAI.PlanarFalconer.measurable_sourceAngularTransform
  t135 := OAI.PlanarFalconer.measurable_sourceRadialDensity
  t136 := OAI.PlanarFalconer.measurable_sourceRadialUnit
  t137 := OAI.PlanarFalconer.measurable_sourceSliceEnergy
  t138 := OAI.PlanarFalconer.min_step
  t139 := OAI.PlanarFalconer.noAtoms_of_ball_bound
  t140 := OAI.PlanarFalconer.norm_integral_coeff_square
  t141 := OAI.PlanarFalconer.normalized_restriction_ball_bound
  t142 := OAI.PlanarFalconer.outer_exponent_identity
  t143 := OAI.PlanarFalconer.outer_profile_gain
  t144 := OAI.PlanarFalconer.parameter_loss_bound
  t145 := OAI.PlanarFalconer.periodic_sourceAngle
  t146 := OAI.PlanarFalconer.planeDot_abs_le
  t147 := OAI.PlanarFalconer.plane_compact_fourier_bound
  t148 := OAI.PlanarFalconer.policyDepth_mem_representatives
  t149 := OAI.PlanarFalconer.policyDescriptor_anchor_mem
  t150 := OAI.PlanarFalconer.policyDescriptor_origin
  t151 := OAI.PlanarFalconer.policyDescriptor_valid
  t152 := OAI.PlanarFalconer.policy_direct_payment
  t153 := OAI.PlanarFalconer.policy_interior_interval
  t154 := OAI.PlanarFalconer.policy_prefix_payment
  t155 := OAI.PlanarFalconer.policy_representatives_card
  t156 := OAI.PlanarFalconer.policy_suffix_payment
  t157 := OAI.PlanarFalconer.potential_le
  t158 := OAI.PlanarFalconer.potential_mono
  t159 := OAI.PlanarFalconer.potential_near_final
  t160 := OAI.PlanarFalconer.profile_increments_telescope
  t161 := OAI.PlanarFalconer.projectedMeasure_finite
  t162 := OAI.PlanarFalconer.projected_energy_formula
  t163 := OAI.PlanarFalconer.projected_energy_weighted_formula
  t164 := OAI.PlanarFalconer.projectionTestCount_transfer
  t165 := OAI.PlanarFalconer.quadratic_stationary_expansion_L1
  t166 := OAI.PlanarFalconer.radial_parameters
  t167 := OAI.PlanarFalconer.retainedClass_mass_sum_le_one
  t168 := OAI.PlanarFalconer.rieszEnergyOn_convolution_probability_le
  t169 := OAI.PlanarFalconer.rieszEnergyOn_plane
  t170 := OAI.PlanarFalconer.rieszEnergy_lt_top_of_ball_bound
  t171 := OAI.PlanarFalconer.sineKernel_shift_integral
  t172 := OAI.PlanarFalconer.smooth_iteratedDeriv
  t173 := OAI.PlanarFalconer.sourceAngularH_le_of_enorm
  t174 := OAI.PlanarFalconer.sourceAngularH_two_profile
  t175 := OAI.PlanarFalconer.sourceAngularRadius_inv
  t176 := OAI.PlanarFalconer.sourceArcLength_finite
  t177 := OAI.PlanarFalconer.sourceDensityMeasure_finite
  t178 := OAI.PlanarFalconer.sourceEnergyConstant_pos
  t179 := OAI.PlanarFalconer.sourceFourier_integral_swap
  t180 := OAI.PlanarFalconer.sourceMollification_radial_test_tendsto
  t181 := OAI.PlanarFalconer.sourceMollifier_compact
  t182 := OAI.PlanarFalconer.sourceMollifier_energy_le
  t183 := OAI.PlanarFalconer.sourceMollifier_nonneg
  t184 := OAI.PlanarFalconer.sourceMollifier_smooth
  t185 := OAI.PlanarFalconer.sourceMollifier_support
  t186 := OAI.PlanarFalconer.sourceProjection_sub
  t187 := OAI.PlanarFalconer.sourceRadialDensity_le
  t188 := OAI.PlanarFalconer.sourceRadialUnit_withDensity
  t189 := OAI.PlanarFalconer.sourceSchwartzFiber_density
  t190 := OAI.PlanarFalconer.sourceSchwartzFiber_nonneg
  t191 := OAI.PlanarFalconer.sourceSchwartzFiber_sliceEnergy
  t192 := OAI.PlanarFalconer.sourceSymbolScale_pos
  t193 := OAI.PlanarFalconer.sourceTestMask_contDiff
  t194 := OAI.PlanarFalconer.sourceTestNorm_eq_densityNorm
  t195 := OAI.PlanarFalconer.sourceTestNorm_lowerSemicontinuous
  t196 := OAI.PlanarFalconer.sourceTestNorm_measurable_test_bound
  t197 := OAI.PlanarFalconer.sourceTestNorm_mono
  t198 := OAI.PlanarFalconer.sourceTestNorm_smul_le
  t199 := OAI.PlanarFalconer.source_fiber_lp_bound
  t200 := OAI.PlanarFalconer.source_fourier_energy_identity
  t201 := OAI.PlanarFalconer.source_slice_average_energy
  t202 := OAI.PlanarFalconer.spatialAnchorMask_eq
  t203 := OAI.PlanarFalconer.spatialFourierCoeff_integrable
  t204 := OAI.PlanarFalconer.spatialFourierCost_nonneg
  t205 := OAI.PlanarFalconer.spatialFourierPhase_continuous
  t206 := OAI.PlanarFalconer.spatialFourierPhase_norm
  t207 := OAI.PlanarFalconer.spatialFourierSeparation
  t208 := OAI.PlanarFalconer.spatialInverseDistance_separation
  t209 := OAI.PlanarFalconer.support_subset_carrier
  t210 := OAI.PlanarFalconer.symbolDerivativeConstant_one_le
  t211 := OAI.PlanarFalconer.uniform_inheritedMaskProduct_bound
  t212 := OAI.PlanarFalconer.uniform_parallel_mask_support
  t213 := OAI.PlanarFalconer.uniform_parallel_width_transfer
  t214 := OAI.PlanarFalconer.uniform_projection_mask_support
  t215 := OAI.PlanarFalconer.uniform_projection_width_transfer
  t216 := OAI.PlanarFalconer.unitCircle_compactSpace
  t217 := OAI.PlanarFalconer.weighted_power_cancel
  t218 := OAI.PlanarFalconer.weighted_power_square
}
end

theorem OMA.solution : OMA.R_wp_falconer_s_conjecture_R2_H2_R2_H2_R1.H1 := by
  intro _c0; exact @_falc_cut_1_proved _c0
