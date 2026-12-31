import OMAReductions.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-!
-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0)
-- Credit: OpenAI; @laurilehtinen (Lean 4.33.1 skeleton block R_D R: 13..14)
-/

section
open scoped BigOperators BoundedContinuousFunction Classical ComplexOrder Convolution ENNReal FourierTransform InnerProductSpace Matrix Matrix.Norms.Elementwise MatrixOrder Pointwise RealInnerProductSpace Topology
variable [_ca : RestrCutA] [_cb : RestrCutB] [_cc : RestrCutC]
namespace OAI.Analysis.PDE.Green
private theorem contDiffOn_partialFirstDerivative : ∀ {E A F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup A] [inst_3 : NormedSpace Real A] [inst_4 : NormedAddCommGroup F] [inst_5 : NormedSpace Real F] {Ω : Set (Prod E A)}, IsOpen Ω → ∀ {f : Prod E A → F}, ContDiffOn Real (WithTop.some Top.top) f Ω → ContDiffOn Real (WithTop.some Top.top) (OAI.Analysis.PDE.Green.partialFirstDerivative f) Ω := _ca.t216
end OAI.Analysis.PDE.Green
namespace OAI.Analysis.PDE.Green
private theorem hasFDerivAt_first_section : ∀ {E A F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup A] [inst_3 : NormedSpace Real A] [inst_4 : NormedAddCommGroup F] [inst_5 : NormedSpace Real F] {Ω : Set (Prod E A)}, IsOpen Ω → ∀ {f : Prod E A → F}, ContDiffOn Real (WithTop.some Top.top) f Ω → ∀ (x : E) (a : A), Membership.mem Ω (x, a) → HasFDerivAt (fun (y : E) => f (y, a)) (OAI.Analysis.PDE.Green.partialFirstDerivative f (x, a)) x := _ca.t236
end OAI.Analysis.PDE.Green
namespace OAI.Analysis.PDE.Schauder
private theorem contDiff_radialCutoff : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (r : Real), ContDiff Real (WithTop.some Top.top) (OAI.Analysis.PDE.Schauder.radialCutoff (E := E) r) := _cb.t169
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.PDE.Schauder
private theorem hasCompactSupport_radialCutoff : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] {r : Real}, LT.lt (0 : Real) r → HasCompactSupport (OAI.Analysis.PDE.Schauder.radialCutoff (E := E) r) := _cb.t178
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.PDE.Schauder
private theorem radialCutoff_le_one : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (r : Real) (y : E), LE.le (OAI.Analysis.PDE.Schauder.radialCutoff (E := E) r y) (1 : Real) := _cb.t201
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.PDE.Schauder
private theorem radialCutoff_nonneg : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (r : Real) (y : E), LE.le (0 : Real) (OAI.Analysis.PDE.Schauder.radialCutoff (E := E) r y) := _cb.t202
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.PDE.Schauder
private theorem radialCutoff_zero : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] {r : Real}, LT.lt (0 : Real) r → ∀ {y : E}, LE.le (HMul.hMul (2 : Real) r) (Norm.norm y) → Eq (OAI.Analysis.PDE.Schauder.radialCutoff (E := E) r y) (0 : Real) := _cb.t204
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.PDE.Schauder
private theorem contDiff_cutoffCommutatorEntry : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] (χ u : E → Real), ContDiff Real (3 : WithTop ENat) χ → ContDiff Real (2 : WithTop ENat) u → ∀ (v w : E), ContDiff Real (1 : WithTop ENat) (OAI.Analysis.PDE.Schauder.cutoffCommutatorEntry χ u v w) := _cc.t100
end OAI.Analysis.PDE.Schauder
namespace OAI.Analysis.PDE.Schauder
private theorem hasCompactSupport_cutoffCommutatorEntry : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] (χ u : E → Real), HasCompactSupport χ → ∀ (v w : E), HasCompactSupport (OAI.Analysis.PDE.Schauder.cutoffCommutatorEntry χ u v w) := _cc.t109
end OAI.Analysis.PDE.Schauder

-- === SRC: wpc-restriction-conjecture.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean ===
-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Linear ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
namespace OAI.Analysis.PDE.Weak
variable {X E : Type 0} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (μ : Measure X) [IsLocallyFiniteMeasure μ]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Regularity ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ} {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
public def WeakRegularity (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) :
    ℕ → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) → Prop
  | 0, _ => True
  | k + 1, u => ∀ i : Fin (m + 1), ∃ g : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) u g ∧ WeakRegularity Ω k g
public def H1Regularity (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) : ℕ → H1Pair m → Prop
  | 0, _ => True
  | k + 1, p => ∀ i : Fin (m + 1), ∃ q : H1Pair m, q ∈ H1Zero univ ∧
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) p.1 q.1 ∧
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) p.2 q.2 ∧ H1Regularity Ω k q
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.RegularityProduct ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ} {E F : Type 0}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.RegularityAlgebra ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ} {E F : Type 0}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
public def FunctionWeakRegularity (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (k : ℕ)
    (u : OAI.Analysis.PDE.Variational.CellCoordinates m → E) : Prop :=
  ∃ U : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
    (∀ᵐ x ∂volume, x ∈ Ω → u x = U x) ∧ WeakRegularity Ω k U
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.RegularityVector ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.NormalRegularity ===
section
noncomputable section
open Set Filter _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.RegularityEntries ===
section
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Weak.Uniqueness ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.DifferentiatedEquation ===
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Divergence ===
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.RegularDivergence ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.RegularSource ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Halfspace.Regularity ===
section
noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.ValueRegularity ===
section
noncomputable section
open Set Filter _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Halfspace.Smooth ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.SmoothRegularity ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Halfspace.LocalSmooth ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.LocalProduct ===
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
namespace OAI.Analysis.PDE.Weak
variable {X E F : Type 0} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.SupportedRegularity ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ} {E F : Type 0}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
public def SupportedRegularityOn (Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) :
    ℕ → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) → Prop
  | 0, u => ∀ᵐ x ∂volume, x ∉ K → u x = 0
  | k + 1, u => (∀ᵐ x ∂volume, x ∉ K → u x = 0) ∧
      ∀ i : Fin (m + 1), ∃ g : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
        HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) u g ∧
          SupportedRegularityOn Ω K k g
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.DerivativeFamily ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ} {E : Type 0}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
public def supportedDerivativeChoiceOn (Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (k : ℕ)
    (u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))) (i : Fin (m + 1)) :
    Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) := by
  classical
  exact if h : SupportedRegularityOn Ω K (k + 1) u then Classical.choose (h.2 i) else 0
public def weakDerivativeWordOn (Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (k : ℕ)
    (u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))) :
    List (Fin (m + 1)) → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))
  | [] => u
  | i :: α => supportedDerivativeChoiceOn Ω K (k - (α.length + 1)) (weakDerivativeWordOn Ω K k u α) i
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.InteriorRegularity ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.SmoothInterior ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.LocalFamily ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Halfspace.Family ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.Normed.Function.Sobolev.HalfspaceRegularity ===
section
open Set Filter _root_.MeasureTheory
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev
open OAI.Analysis.PDE.Weak OAI.Analysis.PDE.Variational
end OAI.Analysis.Normed.Function.Sobolev
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.BoundaryTraceBox ===
section
noncomputable section
open Set _root_.MeasureTheory
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
public def traceLower (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (j : Fin (m + 1)) (r t : ℝ) : OAI.Analysis.PDE.Variational.CellCoordinates m :=
  Function.update (fun i ↦ x i - r) j t
public def traceUpper (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (j : Fin (m + 1)) (r t : ℝ) : OAI.Analysis.PDE.Variational.CellCoordinates m :=
  Function.update (fun i ↦ x i + r) j t
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.BoundaryTraceEnergy ===
section
noncomputable section
open Set _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational OAI.Analysis.PDE.Green
variable {m : ℕ}
section Indicator
variable {X E : Type 0} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X}
public def indicatorL2 (s : Set X) (hs : MeasurableSet s) : Lp E 2 μ →L[ℝ] Lp E 2 μ :=
  fieldMultiplierCLM (s.indicator fun _ ↦ ContinuousLinearMap.id ℝ E)
    (aestronglyMeasurable_const.indicator hs)
    (ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ s
      · simpa only [indicator_of_mem hx] using ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)
      · simp only [indicator_of_notMem hx, norm_zero, zero_le_one])
end Indicator
section IndicatorEnergy
variable {X E : Type 0} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure X}
end IndicatorEnergy
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.BoundaryTrace ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
open scoped Topology
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Classical.Gradient ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Classical.Divergence ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
public def classicalDivergence (H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) : ℝ :=
  ∑ i : Fin (m + 1), fderiv ℝ (fun y ↦ H y i) x (Pi.single i 1)
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Classical.Equation ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.BoundaryClassical ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Chart.Regularity ===
section
noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.NormalCoordinates ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.SmoothChart ===
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational OAI.Analysis.PDE.Elliptic
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.CurvedRegularity ===
section
noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.PeriodicRegularity ===
section
noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Classical.Glue ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Classical.Locality ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
open scoped Topology
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.GlobalProduct ===
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
namespace OAI.Analysis.PDE.Weak
variable {X E F : Type 0} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.SupportedRegularity ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ} {E F : Type 0}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
public def SupportedRegularity (K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) :
    ℕ → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) → Prop
  | 0, u => ∀ᵐ x ∂volume, x ∉ K → u x = 0
  | k + 1, u => (∀ᵐ x ∂volume, x ∉ K → u x = 0) ∧
      ∀ i : Fin (m + 1), ∃ g : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
        HasWeakDirectionalDerivativeOn volume univ (Pi.single i 1) u g ∧
          SupportedRegularity K k g
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.DerivativeFamily ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ} {E : Type 0}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
public def supportedDerivativeChoice (K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (k : ℕ)
    (u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))) (i : Fin (m + 1)) :
    Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) := by
  classical
  exact if h : SupportedRegularity K (k + 1) u then Classical.choose (h.2 i) else 0
public def weakDerivativeWord (K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (k : ℕ)
    (u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))) :
    List (Fin (m + 1)) → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))
  | [] => u
  | i :: α => supportedDerivativeChoice K (k - (α.length + 1)) (weakDerivativeWord K k u α) i
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.LocalFamily ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.SobolevEllipticInterior ===
section
open Set _root_.MeasureTheory Filter
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Classical.Solution ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Classical.LocalSolution ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.PeriodicClassical ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Classical.Periodicity ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.GlobalBoundaryGlue ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational OAI.Analysis.Calculus.SmoothExtension
variable {m : ℕ}
public def closedDirichletValue (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) :
    OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := Ω.indicator v
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.GlobalBoundaryCell ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.PeriodicDirichletSmooth ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.CoefficientExtension ===
section
open Set _root_.MeasureTheory Filter
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {X E : Type 0} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X}
public def identityExtendCoefficient (Ω : Set X) (A : X → E →L[ℝ] E) : X → E →L[ℝ] E := by
  classical
  exact Ω.piecewise A (fun _ ↦ ContinuousLinearMap.id ℝ E)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Weak.PeriodicDirichletWeakExistence ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational OAI.Analysis.PDE.Dirichlet
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.PeriodicDirichletClassicalExistence ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.PeriodicDirichletData ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.PeriodicDirichletSublevel ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.SmoothPeriodicExtensionPath ===
section
noncomputable section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.SmoothExtension
variable {n : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Closed.DerivativeTrace ===
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance closedTraceFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance closedTraceFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance closedTraceSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedTraceSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedTraceThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedTraceThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedTraceFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedTraceFourthSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.ChartDerivativeTrace ===
section
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.SlopeFromGradient ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.CurvedHolder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace
open scoped Topology
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.FieldCalculus ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.PDE.Dirichlet InnerProductSpace
section Calculus
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def fieldDerivative (u : E → ℝ) (T : E → E) (x : E) : ℝ := fderiv ℝ u x (T x)
end Calculus
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.FieldBounds ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.PDE.Dirichlet InnerProductSpace Filter
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.LogFieldHolder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology
public def chartFieldNormal {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (T F : E → E) (v z : E) : ℝ :=
  fderiv ℝ (fieldDerivative u T) (F z) (fderiv ℝ F z v)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.HessianNorm ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Correction ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
section Norms
variable {E F G : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
end Norms
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
public def fieldNormalCorrection (u : E → ℝ) (T F : E → E) (v z : E) : ℝ :=
  fderiv ℝ u (F z) (fderiv ℝ T (F z) (fderiv ℝ F z v))
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Curvature ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
public def chartCurvature (u : E → ℝ) (G : E → E) (z : E) : E →L[ℝ] E :=
  fderiv ℝ (gradient (fun y => fderiv ℝ u (G z) (G y))) z
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.FieldRemainder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Filter Set InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.LogRemainderHolder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Chart.Fields ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace
open scoped Topology
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
public def chartTangentField (F P : E → E) (e y : E) : E := fderiv ℝ F (P y) e
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.FlatJet ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace
open scoped Topology
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.EllipticRecovery ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open InnerProductSpace
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.RemainderNorm ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open InnerProductSpace OAI.Analysis.PDE.Dirichlet
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.FlatRemainder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open InnerProductSpace
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.BackgroundRemainder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.LogSupport ===
section
open Set
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.LogRecovery ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore InnerProductSpace
open scoped Matrix ComplexOrder
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Chart.Recovery ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
public def hessianCongruence (Q H : E →L[ℝ] E) : E →L[ℝ] E := Q.adjoint.comp (H.comp Q)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Chart.Error ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Chart.UniformFields ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
section General
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
end General
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Chart.Mixed ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Chart.Hessian ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Density ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.RegularDomainTrace ===
section
open Set Filter InnerProductSpace
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Elliptic
variable {E F : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Closed.HigherRegularity ===
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E F : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance closedHigherFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance closedHigherFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance closedHigherSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedHigherSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedHigherThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedHigherThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedHigherFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedHigherFourthSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.LocalCompactness ===
section
open Set Metric Filter Topology
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.LocalEquicontinuity ===
section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.LocalJetCompactness ===
section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.LocalSolutionLimit ===
section
open Set Metric Filter
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.ThirdDerivativeLimit ===
section
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Lipschitz ===
section
open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Elliptic
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Closed.Equicontinuity ===
section
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Closed.JetCompactness ===
section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.ThirdJetCompactness ===
section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
local instance thirdCompactFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance thirdCompactFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance thirdCompactSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdCompactSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdCompactThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdCompactThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Closed.ThirdLimit ===
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
local instance closedThirdFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance closedThirdFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance closedThirdSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance closedThirdSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance closedThirdThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance closedThirdThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Path.ThirdLimit ===
section
open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder
variable {n : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance pathThirdFirstGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathThirdFirstSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathThirdSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathThirdSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathThirdThirdGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathThirdThirdSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Schauder.Compact ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Metric
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.CompactSchauderAbsorption ===
section
open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.SchauderAbsorption ===
section
open Set Metric Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E P V F ι : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.PointwiseSchauderCover ===
section
open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Schauder
public def JetBoundOnBall {X F₀ F₁ F₂ : Type 0} [MetricSpace X]
    [NormedAddCommGroup F₀] [NormedAddCommGroup F₁] [NormedAddCommGroup F₂]
    (f₀ : X → F₀) (f₁ : X → F₁) (f₂ : X → F₂) (α : ℝ) (x : X) (r M : ℝ) : Prop :=
  ∀ y, dist y x ≤ r → ‖f₀ y‖ ≤ M ∧ ‖f₁ y‖ ≤ M ∧ ‖f₂ y‖ ≤ M ∧
    ∀ z, dist z x ≤ r → ‖f₂ y-f₂ z‖ ≤ M * dist y z ^ α
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.PointwiseHolderAbsorption ===
section
open Set Metric Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E P V F ι : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.C2HolderPositive ===
section
open Set
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Moore.RealOperator ===
section
open Set Filter InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder
public def detOperatorFunctional {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) →ₗ[ℝ] ℝ :=
  (OAI.LinearAlgebra.Moore.mooreDifferentialLinear n A).comp
    ((hessianMatrixLinear OAI.Analysis.Calculus.Quaternion.fourSlots).comp operatorCoordinateMatrix)
public def detRealOperator {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 :=
  OAI.Analysis.PDE.Elliptic.symmetricTraceDual (EuclideanSpace.basisFun (Fin n × Fin 4) ℝ)
    (detOperatorFunctional A)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.C2HolderCoefficient ===
section
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderIsometry ===
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder
public abbrev FullSpaceC2 (E : Type 0) [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ) :=
  C2Holder (F := ℝ) (show (univ : Set E) ⊆ univ from Subset.rfl) α
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
local instance isometryFirstENormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance isometryFirstENormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance isometrySecondENormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance isometrySecondENormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance isometryFirstFNormedGroup : NormedAddCommGroup (F →L[ℝ] ℝ) := inferInstance
local instance isometryFirstFNormedSpace : NormedSpace ℝ (F →L[ℝ] ℝ) := inferInstance
local instance isometrySecondFNormedGroup : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
local instance isometrySecondFNormedSpace : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
public def fullValue (u : FullSpaceC2 E α) (x : E) : ℝ := OAI.Analysis.Normed.Function.Holder.C2Holder.value u ⟨x, mem_univ x⟩
theorem fullValue_norm_le (u : FullSpaceC2 E α) (x : E) : ‖fullValue u x‖ ≤ ‖u‖ :=
  ((OAI.Analysis.Normed.Function.Holder.C2Holder.value u).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le u)
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.SchauderIsometry ===
section
open Set
open scoped ContDiff BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (F →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (F →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.SchauderIsometryEquation ===
section
open Set InnerProductSpace
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Elliptic
variable {E F : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
public def isometryConjugate (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) : E →L[ℝ] E :=
  e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp e.toContinuousLinearEquiv.toContinuousLinearMap)
section FiniteDimensional
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
end FiniteDimensional
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.MooreEquation ===
section
noncomputable section
open Set Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.Average ===
section
noncomputable section
open Set Metric _root_.MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.Normed.Function.Holder
public def segmentPoint {E : Type 0} [AddCommGroup E] [Module ℝ E] (a b : E) (t : ℝ) : E :=
  (1 - t) • a + t • b
public def segmentAverage {E F : Type 0} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (a b : E) : F :=
  ∫ t in (0 : ℝ)..1, g (segmentPoint a b t)
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.ConvexExtension ===
section
noncomputable section
open Set InnerProductSpace
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder
variable {E F : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.LocalHolder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.FixedChart ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Schauder.Coefficient ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Schauder.Chart ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Schauder.Drift ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
open scoped Topology
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
public def chartDrift (A : E → E →L[ℝ] E) (P : E → E) (x : E) : E :=
  ∑ i, fderiv ℝ (fderiv ℝ P) x (A x (stdOrthonormalBasis ℝ E i))
    (stdOrthonormalBasis ℝ E i)
public def inverseChartDrift (A : E → E →L[ℝ] E) (G P : E → E) (y : E) : E :=
  fderiv ℝ P (G y) (chartDrift
    (fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z))) G y)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Schauder.Trace ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
public def secondTrace (D : E →L[ℝ] E →L[ℝ] E) (A : E →L[ℝ] E) : E :=
  ∑ i, D (A (stdOrthonormalBasis ℝ E i)) (stdOrthonormalBasis ℝ E i)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Schauder.DriftHolder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local instance driftHolderSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance driftHolderSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.DirichletChartHolderFields ===
section
open Set InnerProductSpace
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder
variable {E F : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.Matrix ===
section
noncomputable section
open Set InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Elliptic
end OAI.Analysis.PDE.Nonlinear
end
end


-- === SRC: wpc-restriction-conjecture.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean ===
-- === MOD: OAI.Analysis.PDE.Nonlinear.MatrixPositive ===
section
noncomputable section
open Set InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Elliptic
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.EuclideanCoefficient ===
section
open InnerProductSpace
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
variable {m : ℕ}
local instance euclideanCoefficientMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance euclideanCoefficientMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
public def euclideanCoefficientMatrix : ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ where
  toFun A i j := inner ℝ (A (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)
  map_add' A B := by
    ext i j
    exact inner_add_left _ _ _
  map_smul' c A := by
    ext i j
    exact real_inner_smul_left _ _ _
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.EuclideanCoefficientHolder ===
section
open InnerProductSpace Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ}
local instance euclideanHolderMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance euclideanHolderMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
local instance euclideanHolderMatrixMapGroup :
    NormedAddCommGroup (((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) →L[ℝ] (Fin m → Fin m → ℝ)))
theorem norm_euclideanCoefficientMatrix_le (A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) :
    ‖euclideanCoefficientMatrix A‖ ≤ ‖A‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg A)).mpr
  intro i j
  change ‖inner ℝ (A (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)‖ ≤ ‖A‖
  calc
    _ ≤ ‖A (EuclideanSpace.single i 1)‖ * ‖(EuclideanSpace.single j 1 : (EuclideanSpace ℝ (Fin m)))‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖A‖ := by simpa using A.le_opNorm (EuclideanSpace.single i 1)
public def euclideanCoefficientMatrixCLM : ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  euclideanCoefficientMatrix.mkContinuous 1 (fun A => by simpa using norm_euclideanCoefficientMatrix_le A)
theorem norm_euclideanCoefficientMatrixCLM_le : ‖(euclideanCoefficientMatrixCLM (m := m))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  change ‖euclideanCoefficientMatrix A‖ ≤ 1 * ‖A‖
  simpa only [one_mul] using norm_euclideanCoefficientMatrix_le A
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.EuclideanChartEquation ===
section
open InnerProductSpace Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ}
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.InteriorPointwiseFields ===
section
open Set Metric
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
variable {E F : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Schauder.Curvature ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local instance schauderCurvatureSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance schauderCurvatureSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance schauderCurvatureHessianGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance schauderCurvatureHessianSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Schauder.Hessian ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.LocalHolder ===
section
noncomputable section
open Set Metric
open scoped Topology
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
theorem holder_of_support_separated
    {E F : Type 0} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) (x₀ : E) {r R α C M : ℝ}
    (hrR : r < R) (hα : 0 ≤ α) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hs : ∀ x, x ∉ closedBall x₀ r → f x = 0)
    (hb : ∀ x, ‖f x‖ ≤ M)
    (hh : ∀ x ∈ closedBall x₀ R, ∀ y ∈ closedBall x₀ R,
      ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α) :
    ∀ x y, ‖f x - f y‖ ≤ (C + 2 * M / (R - r) ^ α) * ‖x - y‖ ^ α := by
  have hgap : 0 < (R - r) ^ α := Real.rpow_pos_of_pos (sub_pos.mpr hrR) _
  have hcoef : 0 ≤ C + 2 * M / (R - r) ^ α := by positivity
  have hout (x y : E) (hx : x ∉ closedBall x₀ R) :
      ‖f x - f y‖ ≤ (C + 2 * M / (R - r) ^ α) * ‖x - y‖ ^ α := by
    have hxr : x ∉ closedBall x₀ r := fun h => hx (closedBall_subset_closedBall hrR.le h)
    rw [hs x hxr]
    by_cases hy : y ∈ closedBall x₀ r
    · have hd : R - r ≤ ‖x - y‖ := by
        have hx' : R < dist x x₀ := lt_of_not_ge hx
        have ht := dist_triangle x y x₀
        have hy' : dist y x₀ ≤ r := hy
        rw [dist_eq_norm x y] at ht
        linarith only [hx', ht, hy']
      have hp := Real.rpow_le_rpow (sub_nonneg.mpr hrR.le) hd hα
      have hratio : 2 * M ≤ (2 * M / (R - r) ^ α) * ‖x - y‖ ^ α := by
        calc
          _ = (2 * M / (R - r) ^ α) * (R - r) ^ α := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
      simp only [zero_sub, norm_neg]
      calc
        ‖f y‖ ≤ M := hb y
        _ ≤ 2 * M := by linarith only [hM]
        _ ≤ (2 * M / (R - r) ^ α) * ‖x - y‖ ^ α := hratio
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hC])
          (Real.rpow_nonneg (norm_nonneg _) _)
    · rw [hs y hy, sub_zero, norm_zero]
      positivity
  intro x y
  by_cases hx : x ∈ closedBall x₀ R
  · by_cases hy : y ∈ closedBall x₀ R
    · exact (hh x hx y hy).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (Real.rpow_nonneg (norm_nonneg _) _))
    · simpa only [norm_sub_rev] using hout y x hy
  · exact hout x y hx
theorem exists_holder_of_support_separated
    {E F : Type 0} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : Continuous f) (hfc : HasCompactSupport f) (x₀ : E)
    {r R α C : ℝ} (hrR : r < R) (hα : 0 ≤ α) (hC : 0 ≤ C)
    (hs : ∀ x, x ∉ closedBall x₀ r → f x = 0)
    (hh : ∀ x ∈ closedBall x₀ R, ∀ y ∈ closedBall x₀ R,
      ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α) :
    ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap E F α, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = f x := by
  obtain ⟨M, hb⟩ := hfc.exists_bound_of_continuous hf
  have hM : 0 ≤ M := (norm_nonneg (f 0)).trans (hb 0)
  let b := BoundedContinuousFunction.ofNormedAddCommGroup f hf M hb
  have hh' : ∀ x y, ‖b x - b y‖ ≤ (C + 2 * M / (R - r) ^ α) * dist x y ^ α := by
    intro x y
    change ‖f x - f y‖ ≤ _
    simpa only [dist_eq_norm] using holder_of_support_separated f x₀ hrR hα hC hM hs hb hh x y
  exact ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα b hh', fun _ => rfl⟩
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.CutoffJet ===
section
noncomputable section
open Set Metric
open scoped Topology
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
local instance cutoffFirstGroup (E : Type 0) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance cutoffFirstSpace (E : Type 0) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance cutoffSecondGroup (E : Type 0) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance cutoffSecondSpace (E : Type 0) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
public def cutoffCommutator {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  u x • fderiv ℝ (fderiv ℝ χ) x +
    (fderiv ℝ χ x).smulRight (fderiv ℝ u x) +
    (fderiv ℝ u x).smulRight (fderiv ℝ χ x)
theorem cutoff_hessian {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (hχ : ContDiff ℝ 2 χ) (hu : ContDiff ℝ 2 u) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y => χ y * u y)) x =
      χ x • fderiv ℝ (fderiv ℝ u) x + cutoffCommutator χ u x := by
  ext v w
  simp only [cutoffCommutator, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rw [OAI.Analysis.PDE.Dirichlet.hessian_mul hχ hu]
  ring
theorem contDiff_cutoffCommutator {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (hχ : ContDiff ℝ 3 χ) (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (cutoffCommutator χ u) := by
  have hDχ : ContDiff ℝ 2 (fderiv ℝ χ) := hχ.fderiv_right (by norm_num)
  have hDDχ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ χ)) := hDχ.fderiv_right (by norm_num)
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  exact (((hu.of_le (by norm_num)).smul hDDχ).add
    ((hDχ.of_le (by norm_num)).smulRight hDu)).add
    (hDu.smulRight (hDχ.of_le (by norm_num)))
theorem hasCompactSupport_cutoffCommutator {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (hχc : HasCompactSupport χ) :
    HasCompactSupport (cutoffCommutator χ u) := by
  apply hχc.mono'
  intro x hx
  by_contra hnot
  apply hx
  ext v w
  have hD : fderiv ℝ χ x = 0 := fderiv_of_notMem_tsupport ℝ hnot
  have hDD : fderiv ℝ (fderiv ℝ χ) x = 0 :=
    fderiv_of_notMem_tsupport ℝ (fun h => hnot (tsupport_fderiv_subset ℝ h))
  simp [cutoffCommutator, hD, hDD]
theorem exists_cutoff_hessian_holder
    {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (χ u : E → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (hu : ContDiff ℝ 2 u) (x₀ : E) {r R α C : ℝ}
    (hrR : r < R) (hR : 0 ≤ R) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hs : ∀ x, x ∉ closedBall x₀ r → χ x = 0)
    (hh : ∀ x ∈ closedBall x₀ R, ∀ y ∈ closedBall x₀ R,
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * ‖x - y‖ ^ α) :
    ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] E →L[ℝ] ℝ) α,
      ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ (fun y => χ y * u y)) x := by
  have hDD : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hDD.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀ (mem_closedBall_self hR))
  obtain ⟨K, hK, _, hKh⟩ := OAI.Analysis.PDE.Schauder.compact_C1_holder χ (hχ.of_le (by norm_num)) hχc hα hα1
  have hprod : ∀ x ∈ closedBall x₀ R, ∀ y ∈ closedBall x₀ R,
      ‖χ x • fderiv ℝ (fderiv ℝ u) x - χ y • fderiv ℝ (fderiv ℝ u) y‖ ≤
        (C + K * M) * ‖x - y‖ ^ α := by
    intro x hx y hy
    have he : χ x • fderiv ℝ (fderiv ℝ u) x - χ y • fderiv ℝ (fderiv ℝ u) y =
        χ y • (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) +
        (χ x - χ y) • fderiv ℝ (fderiv ℝ u) x := by
      simp only [smul_sub, sub_smul]
      abel
    rw [he]
    calc
      _ ≤ ‖χ y • (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y)‖ +
          ‖(χ x - χ y) • fderiv ℝ (fderiv ℝ u) x‖ := norm_add_le _ _
      _ = |χ y| * ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ +
          |χ x - χ y| * ‖fderiv ℝ (fderiv ℝ u) x‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * (C * ‖x - y‖ ^ α) + (K * ‖x - y‖ ^ α) * M := by
        apply add_le_add
        · apply mul_le_mul _ (hh x hx y hy) (norm_nonneg _) (by norm_num)
          rw [abs_of_nonneg (hχ01 y).1]
          exact (hχ01 y).2
        · exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hKh x y) (hM x hx)
            (norm_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨H, hH⟩ := exists_holder_of_support_separated
    (fun x => χ x • fderiv ℝ (fderiv ℝ u) x) (hχ.continuous.smul hDD)
    hχc.smul_right x₀ hrR hα (by positivity) (by intro x hx; rw [hs x hx, zero_smul]) hprod
  let B := OAI.Analysis.PDE.Schauder.compactC1Holder (cutoffCommutator χ u) (contDiff_cutoffCommutator χ u hχ hu)
    (hasCompactSupport_cutoffCommutator χ u hχc) hα hα1
  refine ⟨H + B, ?_⟩
  intro x
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value H x + cutoffCommutator χ u x = _
  rw [hH x, cutoff_hessian χ u (hχ.of_le (by norm_num)) hu]
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Chart.LocalizationAlgebra ===
section
open Set
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance localizationFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance localizationFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance localizationSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance localizationSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
public structure C2JetHolderBoundsOn (u : E → ℝ) (S : Set E) (α N : ℝ) : Prop where
  value : ∀ x ∈ S, ‖u x‖ ≤ N
  first : ∀ x ∈ S, ‖fderiv ℝ u x‖ ≤ N
  second : ∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ N
  value_sub : ∀ x ∈ S, ∀ y ∈ S, ‖u x-u y‖ ≤ N*‖x-y‖^α
  first_sub : ∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ u x-fderiv ℝ u y‖ ≤ N*‖x-y‖^α
  second_sub : ∀ x ∈ S, ∀ y ∈ S,
    ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ N*‖x-y‖^α
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Chart.LocalizationCurvature ===
section
open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Elliptic
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Chart.LocalizationJets ===
section
open Set Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local instance chartJetsFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance chartJetsFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance chartJetsSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance chartJetsSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
public def chartJetConstant (L D α : ℝ) : ℝ :=
  1+L+(L^2+L)+(L^2*L^α+(3*L^2+L)*D)+L*D+(L^2+L)*D
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Chart.LocalizationSupport ===
section
open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.Reflection ===
section
noncomputable section
open Set Metric InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def normalReflection (e : E) : E ≃ₗᵢ[ℝ] E := (ℝ ∙ e)ᗮ.reflection
public def normalProjection (e x : E) : E := x - inner ℝ e x • e
omit [FiniteDimensional ℝ E] in
theorem normalReflection_apply (e x : E) (he : ‖e‖ = 1) :
    normalReflection e x = x - (2 * inner ℝ e x) • e := by
  rw [normalReflection, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, he]
  norm_num [← mul_smul, neg_sub]
  simp [two_smul, two_mul, add_smul]
public def oddNormalExtension (e : E) (f : E → ℝ) (x : E) : ℝ :=
  if 0 ≤ inner ℝ e x then f x else -f (normalReflection e x)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.Compact ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Interpolation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Metric
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.ScaledInterpolation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Metric
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.RestrictedInterpolation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Metric
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.GradientRestricted ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Metric InnerProductSpace
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.NormalJet ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace
open scoped Topology
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.Jets ===
section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Elliptic OAI.Analysis.PDE.Dirichlet
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.C2Reflection ===
section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.Laplacian ===
section
noncomputable section
open Set InnerProductSpace Laplacian
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.SchauderZero ===
section
noncomputable section
open Set Metric InnerProductSpace Laplacian
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.SupportBounds ===
section
noncomputable section
open Set Metric
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
local instance supportFirstGroup (m : ℕ) : NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance supportFirstSpace (m : ℕ) : NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance supportSecondGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance supportSecondSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Chart.Localization ===
section
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local instance chartLocalFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance chartLocalFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance chartLocalSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance chartLocalSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Chart.LocalizationUniformLinear ===
section
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Schauder
variable {m : ℕ}
local instance uniformLinearFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance uniformLinearFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance uniformLinearSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance uniformLinearSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
public def affineJetConstant (P α : ℝ) : ℝ :=
  1+P+P^2+P^α+P^α*P+P^α*P^2
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Chart.LocalizationUniformInteriorJets ===
section
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ}
local instance interiorJetFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance interiorJetFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance interiorJetSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance interiorJetSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.CutoffForcing ===
section
noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
public def matrixEntryCLM {m : ℕ} (i j : Fin m) : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : (Fin m → Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
public def cutoffForcing {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (χ u : EuclideanSpace ℝ (Fin m) → ℝ)
    (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) (hu : ContDiff ℝ 2 u) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.bilinear hα (ContinuousLinearMap.mul ℝ ℝ)
      (compactC1Holder χ (hχ.of_le (by norm_num)) hχc hα hα1) F +
    ∑ i, ∑ j, OAI.Analysis.Normed.Function.Holder.HolderMap.bilinear hα (ContinuousLinearMap.mul ℝ ℝ)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (matrixEntryCLM i j) A)
      (compactC1Holder
        (cutoffCommutatorEntry χ u (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        (contDiff_cutoffCommutatorEntry χ u hχ hu _ _)
        (hasCompactSupport_cutoffCommutatorEntry χ u hχc _ _) hα hα1)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.LocalBootstrap ===
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Freeze ===
section
noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Unscale ===
section
noncomputable section
open Set Metric
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Pointwise ===
section
noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Congruence ===
section
noncomputable section
open Set Matrix
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
public def matrixCongruenceCLM {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => P * A * P.transpose
    map_add' := by intro A B; simp only [Matrix.mul_add, Matrix.add_mul]
    map_smul' := by intro c A; simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.AffineHolder ===
section
noncomputable section
open Set Metric Matrix
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
public def holderLinearAffinePullback {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
    (hα : 0 ≤ α) (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ : E) (L : E →L[ℝ] E) : OAI.Analysis.Normed.Function.Holder.HolderMap E F α := by
  let φ : C(E, E) := ⟨fun x => x₀ + L x, continuous_const.add L.continuous⟩
  let b : E →ᵇ F := (OAI.Analysis.Normed.Function.Holder.HolderMap.value f).compContinuous φ
  refine OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα b (C := ‖f‖ * ‖L‖ ^ α) ?_
  intro x y
  change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + L x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + L y)‖ ≤ _
  have he : x₀ + L x - (x₀ + L y) = L (x - y) := by rw [map_sub]; abel
  have h := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (x₀ + L x) (x₀ + L y)
  rw [dist_eq_norm, he] at h
  rw [dist_eq_norm]
  calc
    _ ≤ ‖f‖ * ‖L (x - y)‖ ^ α := h
    _ ≤ ‖f‖ * (‖L‖ * ‖x - y‖) ^ α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (L.le_opNorm _) hα) (norm_nonneg _)
    _ = _ := by rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]; ring
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.MatrixBounds ===
section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
local instance boundaryMatrixGroup (m : ℕ) : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance boundaryMatrixSpace (m : ℕ) : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
local instance boundaryMatrixOperatorGroup (m : ℕ) : NormedAddCommGroup
    (Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup ((Fin m → Fin m → ℝ) →L[ℝ] (Fin m → Fin m → ℝ)))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.Normalization ===
section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Unnormalize ===
section
noncomputable section
open Set Metric
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.Unnormalize ===
section
noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.ScaledEquiv ===
section
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
public def scaledLinearEquiv {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E ≃L[ℝ] E) {r : ℝ} (hr : r ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse
    (r • L.toContinuousLinearMap) (r⁻¹ • L.symm.toContinuousLinearMap)
    (fun y => by simp [map_smul, smul_smul, hr])
    (fun y => by simp [map_smul, smul_smul, hr])
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Chart.LocalizationUniformInterior ===
section
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
variable {m : ℕ}
local instance interiorCutoffFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance interiorCutoffFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance interiorCutoffSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance interiorCutoffSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.Dilation ===
section
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.Coefficient ===
section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
public def normalizedHolderCoefficient {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (x₀ : EuclideanSpace ℝ (Fin m))
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Q : Matrix (Fin m) (Fin m) ℝ) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.map (matrixCongruenceCLM Q) (holderLinearAffinePullback hα A x₀ L)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.NormalizedFamily ===
section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.Freeze ===
section
noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.UniformFreeze ===
section
noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.FrozenOperator ===
section
noncomputable section
open Set Metric Matrix
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
public structure BoundaryFrozenData {m : ℕ} {α : ℝ}
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (x₀ : EuclideanSpace ℝ (Fin m)) (k : Fin m) (r P ell Λ : ℝ) where
  L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)
  B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α
  c : ℝ
  c_pos : 0 < c
  normal : ∀ x, L x k = c * x k
  norm_L : ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ
  norm_inv : ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹
  norm_B : ‖B‖ ≤ 1
  small_B : P * (m : ℝ) * m * ‖B‖ * (1 + (3 : ℝ)^α) ≤ 1 / 2
  support_B : ∀ x, x ∉ closedBall 0 2 → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0
  equation : ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u →
    ∀ x, ‖x‖ ≤ 1 →
      nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y)
        (fun y => u (x₀ + L (r • y))) x =
      r^2 * nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u (x₀ + L (r • x))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.JetTransform ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def gradientPullbackCLM (L : E →L[ℝ] E) : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E E ℝ).flip L
public def affineGradientHolder {α : ℝ} (hα : 0 ≤ α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] ℝ) α) (x₀ : E) (L : E →L[ℝ] E) :
    OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] ℝ) α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (gradientPullbackCLM L) (holderLinearAffinePullback hα V x₀ L)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.HalfspaceInterpolation ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
public def inwardMollifierPoint {m : ℕ} (k : Fin m) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  x + R • EuclideanSpace.single k 1
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.HalfspaceLowerJets ===
section
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.HalfspaceLowerInterpolation ===
section
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.LocalBounds ===
section
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.Interpolation ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.LocalBounds ===
section
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.CutoffOperators ===
section
noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
public def cutoffFirstHolder {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ)
    (hχc : HasCompactSupport χ) (v : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α :=
  compactC1Holder (fun x => fderiv ℝ χ x v)
    (((hχ.fderiv_right (m := 2) (by norm_num)).of_le (by norm_num)).clm_apply contDiff_const)
    (hχc.fderiv_apply ℝ v) hα hα1
public def cutoffSecondHolder {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ)
    (hχc : HasCompactSupport χ) (v w : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α :=
  compactC1Holder (fun x => fderiv ℝ (fderiv ℝ χ) x v w)
    ((((hχ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiff_const).clm_apply contDiff_const)
    (by
      simpa only [Function.comp_def] using
        (((hχc.fderiv ℝ).fderiv_apply ℝ v).comp_left
          (g := fun l : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => l w) rfl)) hα hα1
public def holderMultiply {E : Type 0} [MetricSpace E] {α : ℝ} (hα : 0 ≤ α)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.bilinearCLM hα (ContinuousLinearMap.mul ℝ ℝ) a
public def matrixEntryHolder {m : ℕ} {α : ℝ}
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α) (i j : Fin m) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α := OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (matrixEntryCLM i j) A
public def holderGradientEvaluation {m : ℕ} {α : ℝ} (v : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α →L[ℝ]
      OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α := OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (ContinuousLinearMap.apply ℝ ℝ v)
public def cutoffValueOperator {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α :=
  ∑ i, ∑ j, (holderMultiply hα (matrixEntryHolder A i j)).comp
    (holderMultiply hα (cutoffSecondHolder hα hα1 χ hχ hχc (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))
public def cutoffGradientOperator {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α →L[ℝ]
      OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α :=
  ∑ i, ∑ j, (holderMultiply hα (matrixEntryHolder A i j)).comp
    ((holderMultiply hα (cutoffFirstHolder hα hα1 χ hχ hχc (EuclideanSpace.single i 1))).comp
      (holderGradientEvaluation (EuclideanSpace.single j 1)) +
    (holderMultiply hα (cutoffFirstHolder hα hα1 χ hχ hχc (EuclideanSpace.single j 1))).comp
      (holderGradientEvaluation (EuclideanSpace.single i 1)))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.JetForcing ===
section
noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
public def cutoffJetForcing {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α :=
  holderMultiply hα (compactC1Holder χ (hχ.of_le (by norm_num)) hχc hα hα1) F +
    cutoffValueOperator hα hα1 A χ hχ hχc U + cutoffGradientOperator hα hα1 A χ hχ hχc V
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.UniformCutoff ===
section
noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
public abbrev ScalarHolder (m : ℕ) (α : ℝ) := OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α
public abbrev GradientHolder (m : ℕ) (α : ℝ) :=
  OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α
public abbrev MatrixHolder (m : ℕ) (α : ℝ) :=
  OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α
local instance uniformMatrixNG (m : ℕ) : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance uniformMatrixNS (m : ℕ) : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
local instance uniformGradientNG (m : ℕ) : NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance uniformGradientNS (m : ℕ) : NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance uniformScalarHolderNG (m : ℕ) (α : ℝ) : NormedAddCommGroup (ScalarHolder m α) := inferInstance
local instance uniformScalarHolderNS (m : ℕ) (α : ℝ) : NormedSpace ℝ (ScalarHolder m α) := inferInstance
local instance uniformGradientHolderNG (m : ℕ) (α : ℝ) : NormedAddCommGroup (GradientHolder m α) := inferInstance
local instance uniformGradientHolderNS (m : ℕ) (α : ℝ) : NormedSpace ℝ (GradientHolder m α) := inferInstance
local instance uniformMatrixHolderNG (m : ℕ) (α : ℝ) : NormedAddCommGroup (MatrixHolder m α) := inferInstance
local instance uniformMatrixHolderNS (m : ℕ) (α : ℝ) : NormedSpace ℝ (MatrixHolder m α) := inferInstance
local instance uniformScalarOperatorNG (m : ℕ) (α : ℝ) :
    NormedAddCommGroup (ScalarHolder m α →L[ℝ] ScalarHolder m α) := inferInstance
local instance uniformScalarOperatorNS (m : ℕ) (α : ℝ) :
    NormedSpace ℝ (ScalarHolder m α →L[ℝ] ScalarHolder m α) := inferInstance
local instance uniformGradientOperatorNG (m : ℕ) (α : ℝ) :
    NormedAddCommGroup (GradientHolder m α →L[ℝ] ScalarHolder m α) := inferInstance
local instance uniformGradientOperatorNS (m : ℕ) (α : ℝ) :
    NormedSpace ℝ (GradientHolder m α →L[ℝ] ScalarHolder m α) := inferInstance
public def cutoffValueCoefficientOperator {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α →L[ℝ]
      (OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) := by
  let H := OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α
  exact ∑ i, ∑ j,
    ((ContinuousLinearMap.compL ℝ H H H).flip
      (holderMultiply hα (cutoffSecondHolder hα hα1 χ hχ hχc
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))).comp
      ((OAI.Analysis.Normed.Function.Holder.HolderMap.bilinearCLM hα (ContinuousLinearMap.mul ℝ ℝ)).comp
        (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (matrixEntryCLM i j)))
public def cutoffGradientCoefficientOperator {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α →L[ℝ]
      (OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α →L[ℝ]
        OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) := by
  let H := OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α
  let G := OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α
  exact ∑ i, ∑ j,
    ((ContinuousLinearMap.compL ℝ G H H).flip
      ((holderMultiply hα (cutoffFirstHolder hα hα1 χ hχ hχc (EuclideanSpace.single i 1))).comp
        (holderGradientEvaluation (EuclideanSpace.single j 1)) +
       (holderMultiply hα (cutoffFirstHolder hα hα1 χ hχ hχc (EuclideanSpace.single j 1))).comp
        (holderGradientEvaluation (EuclideanSpace.single i 1)))).comp
      ((OAI.Analysis.Normed.Function.Holder.HolderMap.bilinearCLM hα (ContinuousLinearMap.mul ℝ ℝ)).comp
        (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (matrixEntryCLM i j)))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.CutoffEquation ===
section
noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.Absorption ===
section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.Perturbation ===
section
noncomputable section
open Set Laplacian
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.SmallCoefficients ===
section
noncomputable section
open Set Metric Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
local instance smallBoundaryFirstGroup (m : ℕ) : NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance smallBoundaryFirstSpace (m : ℕ) : NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance smallBoundarySecondGroup (m : ℕ) : NormedAddCommGroup (EuclideanHessian m) := inferInstance
local instance smallBoundarySecondSpace (m : ℕ) : NormedSpace ℝ (EuclideanHessian m) := inferInstance
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.Perturbation ===
section
noncomputable section
open Set Metric Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.Cutoff ===
section
noncomputable section
open Set Metric Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.JetHolder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.CutoffInterpolation ===
section
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local instance interiorCutoffInterpFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance interiorCutoffInterpFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance interiorCutoffInterpMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance interiorCutoffInterpMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.Localized ===
section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local instance interiorLocalCutoffMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance interiorLocalCutoffMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.CutoffEstimate ===
section
noncomputable section
open Set Metric Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftCalculus ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def liftFirstJet (ℓ : E →L[ℝ] ℝ) (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (x : E) : E →L[ℝ] ℝ :=
  (ℓ x * s x) • ℓ + ((ℓ x) ^ 2 / 2) • D x
public def liftSecondJet (ℓ : E →L[ℝ] ℝ) (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (DD : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (s x) • ℓ.smulRight ℓ + (ℓ x) • ((D x).smulRight ℓ + ℓ.smulRight (D x)) +
    ((ℓ x) ^ 2 / 2) • DD x
theorem hasFDerivAt_halfSquare (ℓ : E →L[ℝ] ℝ) (x : E) :
    HasFDerivAt (fun y ↦ (ℓ y) ^ 2 / 2) ((ℓ x) • ℓ) x := by
  have h : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (ℓ x) (ℓ x) := by
    convert! (hasDerivAt_pow 2 (ℓ x)).div_const 2 using 1 ; norm_num
  exact h.comp_hasFDerivAt x ℓ.hasFDerivAt
theorem hasFDerivAt_quadraticLift (ℓ : E →L[ℝ] ℝ)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) (x : E)
    (hs : HasFDerivAt s (D x) x) :
    HasFDerivAt (fun y ↦ (ℓ y) ^ 2 / 2 * s y) (liftFirstJet ℓ s D x) x := by
  convert! (hasFDerivAt_halfSquare ℓ x).mul hs using 1
  ext v
  simp only [liftFirstJet, add_apply, smul_apply, smul_eq_mul]
  ring
theorem hasFDerivAt_liftFirstJet (ℓ : E →L[ℝ] ℝ)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) (DD : E → E →L[ℝ] E →L[ℝ] ℝ)
    (x : E) (hs : HasFDerivAt s (D x) x) (hD : HasFDerivAt D (DD x) x) :
    HasFDerivAt (liftFirstJet ℓ s D) (liftSecondJet ℓ s D DD x) x := by
  have h1 := (ℓ.hasFDerivAt.mul hs).smul_const ℓ
  have h2 := (hasFDerivAt_halfSquare ℓ x).smul hD
  convert! h1.add h2 using 1
  ext v w
  simp only [liftSecondJet, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply]
  ring
@[simp] theorem liftFirstJet_boundary (ℓ : E →L[ℝ] ℝ)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) {x : E} (hx : ℓ x = 0) :
    liftFirstJet ℓ s D x = 0 := by simp [liftFirstJet, hx]
@[simp] theorem liftSecondJet_boundary (ℓ : E →L[ℝ] ℝ)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) (DD : E → E →L[ℝ] E →L[ℝ] ℝ)
    {x : E} (hx : ℓ x = 0) :
    liftSecondJet ℓ s D DD x = (s x) • ℓ.smulRight ℓ := by
  ext v w
  simp [liftSecondJet, hx]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftHolder ===
section
noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Schauder
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem abs_linear_height_sub_le (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) (x y : E) :
    |ℓ x - ℓ y| ≤ ‖x - y‖ := by
  rw [← map_sub, ← Real.norm_eq_abs]
  exact (ℓ.le_opNorm (x - y)).trans (by nlinarith [norm_nonneg (x - y)])
theorem holder_of_boundary_jet_and_derivative
    (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) (f b : E → F)
    {α A B C : ℝ} (hα : 0 < α) (hαone : α < 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (herr : ∀ x, ‖f x - b x‖ ≤ A * |ℓ x| ^ α)
    (htrace : ∀ x y, ‖b x - b y‖ ≤ B * ‖x - y‖ ^ α)
    (hdiff : ∀ x, ℓ x ≠ 0 → DifferentiableAt ℝ f x)
    (hder : ∀ x, ℓ x ≠ 0 → ‖fderiv ℝ f x‖ ≤ C * |ℓ x| ^ (α - 1))
    (x y : E) :
    ‖f x - f y‖ ≤ (C + A * ((2 : ℝ) ^ α + (3 : ℝ) ^ α) + B) * ‖x - y‖ ^ α := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero, le_refl]
  let d := ‖x - y‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hdα : 0 ≤ d ^ α := Real.rpow_nonneg hd.le _
  have hscale : 0 ≤ A * ((2 : ℝ) ^ α + (3 : ℝ) ^ α) + B :=
    add_nonneg (mul_nonneg hA (add_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (by norm_num) _))) hB
  by_cases hnear : 2 * d < |ℓ x|
  · have hheight (z : E) (hz : z ∈ closedBall x d) : d < |ℓ z| := by
      have hz' : ‖x - z‖ ≤ d := by simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev] using hz
      have hl := abs_linear_height_sub_le ℓ hℓ x z
      have ht : |ℓ x| ≤ |ℓ x - ℓ z| + |ℓ z| := by
        simpa only [sub_add_cancel] using abs_add_le (ℓ x - ℓ z) (ℓ z)
      linarith
    have hne (z : E) (hz : z ∈ closedBall x d) : ℓ z ≠ 0 :=
      abs_pos.mp (hd.trans (hheight z hz))
    have hbnd (z : E) (hz : z ∈ closedBall x d) :
        ‖fderiv ℝ f z‖ ≤ C * d ^ (α - 1) := by
      apply (hder z (hne z hz)).trans
      apply mul_le_mul_of_nonneg_left _ hC
      exact Real.rpow_le_rpow_of_nonpos hd (hheight z hz).le (by linarith)
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ hdiff z (hne z hz)) hbnd (convex_closedBall x d)
      (mem_closedBall_self hd.le) (show y ∈ closedBall x d by simp [d, dist_eq_norm, norm_sub_rev])
    have hpow : d ^ (α - 1) * d = d ^ α := by
      rw [Real.rpow_sub_one hd.ne', div_mul_cancel₀ _ hd.ne']
    have hsmall : ‖f x - f y‖ ≤ C * d ^ α := by
      rw [norm_sub_rev (f y), norm_sub_rev y] at hmv
      change ‖f x - f y‖ ≤ C * d ^ (α - 1) * d at hmv
      simpa only [mul_assoc, hpow] using hmv
    exact hsmall.trans (mul_le_mul_of_nonneg_right (by linarith) hdα)
  · have hheightx : |ℓ x| ≤ 2 * d := le_of_not_gt hnear
    have hheighty : |ℓ y| ≤ 3 * d := by
      have hl := abs_linear_height_sub_le ℓ hℓ y x
      rw [norm_sub_rev y] at hl
      have ht : |ℓ y| ≤ |ℓ y - ℓ x| + |ℓ x| := by
        simpa only [sub_add_cancel] using abs_add_le (ℓ y - ℓ x) (ℓ x)
      linarith
    have hxpow := Real.rpow_le_rpow (abs_nonneg (ℓ x)) hheightx hα.le
    have hypow := Real.rpow_le_rpow (abs_nonneg (ℓ y)) hheighty hα.le
    rw [Real.mul_rpow (by norm_num) hd.le] at hxpow hypow
    have ht : ‖f x - f y‖ ≤ ‖f x - b x‖ + ‖b x - b y‖ + ‖f y - b y‖ := by
      calc
        _ ≤ ‖f x - b x‖ + ‖b x - f y‖ := by
          simpa only [dist_eq_norm] using dist_triangle (f x) (b x) (f y)
        _ ≤ _ := by
          have h := dist_triangle (b x) (b y) (f y)
          simp only [dist_eq_norm] at h
          rw [norm_sub_rev (b y)] at h
          linarith
    have hx := herr x
    have hy := herr y
    have hb := htrace x y
    have ha := mul_le_mul_of_nonneg_left hxpow hA
    have ha' := mul_le_mul_of_nonneg_left hypow hA
    change ‖f x - f y‖ ≤ (C + A * ((2 : ℝ) ^ α + (3 : ℝ) ^ α) + B) * d ^ α
    change ‖b x - b y‖ ≤ B * d ^ α at hb
    nlinarith [mul_nonneg hC hdα]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftTaylor ===
section
noncomputable section
open Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem hasFDerivAt_of_holder_remainder
    (f : E → F) (L : E →L[ℝ] F) (x : E) {C α : ℝ} (hα : 0 < α)
    (hbound : ∀ᶠ y in 𝓝 x,
      ‖f y - f x - L (y - x)‖ ≤ C * ‖y - x‖ ^ (1 + α)) :
    HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_tendsto]
  have hmajor : ∀ᶠ y in 𝓝 x,
      ‖y - x‖⁻¹ * ‖f y - f x - L (y - x)‖ ≤ C * ‖y - x‖ ^ α := by
    filter_upwards [hbound] with y hy
    by_cases he : y = x
    · subst y
      simp [Real.zero_rpow hα.ne']
    · have hn : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
      calc
        _ ≤ ‖y - x‖⁻¹ * (C * ‖y - x‖ ^ (1 + α)) :=
          mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hn.le)
        _ = C * ‖y - x‖ ^ α := by
          rw [Real.rpow_add hn, Real.rpow_one]
          field_simp
  have ht : Tendsto (fun y : E ↦ C * ‖y - x‖ ^ α) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun y : E ↦ C * ‖y - x‖ ^ α) :=
      continuous_const.mul
        ((continuous_id.sub continuous_const).norm.rpow_const (fun _ ↦ Or.inr hα.le))
    simpa only [sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero] using hc.tendsto x
  exact squeeze_zero' (Filter.Eventually.of_forall (fun y ↦ mul_nonneg
    (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))) hmajor ht
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftSecond ===
section
noncomputable section
open Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem hasFDerivAt_boundary_firstJet
    (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) (g b : E → F)
    {α C H : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (_ : 0 ≤ H)
    (hb : ∀ x y, ‖b x - b y‖ ≤ H * ‖x - y‖ ^ α)
    (herr : ∀ y, ‖g y - ℓ y • b y‖ ≤ C * |ℓ y| ^ (1 + α))
    {x : E} (hx : ℓ x = 0) :
    HasFDerivAt g (ℓ.smulRight (b x)) x := by
  have hgx : g x = 0 := by
    have ht := herr x
    rw [hx, zero_smul, sub_zero, abs_zero, Real.zero_rpow (by linarith : 1 + α ≠ 0), mul_zero] at ht
    exact norm_eq_zero.mp (le_antisymm ht (norm_nonneg _))
  apply hasFDerivAt_of_holder_remainder _ _ _ hα (C := C + H)
  filter_upwards with y
  have hl : |ℓ y| ≤ ‖y - x‖ := by
    simpa only [hx, sub_zero] using abs_linear_height_sub_le ℓ hℓ y x
  have hpow : |ℓ y| ^ (1 + α) ≤ ‖y - x‖ ^ (1 + α) :=
    Real.rpow_le_rpow (abs_nonneg _) hl (by linarith)
  have hp : ‖y - x‖ * ‖y - x‖ ^ α = ‖y - x‖ ^ (1 + α) := by
    by_cases hy : y = x
    · subst y
      simp [Real.zero_rpow hα.ne', Real.zero_rpow (by linarith : 1 + α ≠ 0)]
    · rw [Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr hy)), Real.rpow_one]
  have he : g y - g x - (ℓ.smulRight (b x)) (y - x) =
      (g y - ℓ y • b y) + ℓ y • (b y - b x) := by
    simp only [hgx, sub_zero, ContinuousLinearMap.smulRight_apply, map_sub, hx, smul_sub, zero_smul]
    abel
  rw [he]
  calc
    _ ≤ ‖g y - ℓ y • b y‖ + ‖ℓ y • (b y - b x)‖ := norm_add_le _ _
    _ ≤ C * ‖y - x‖ ^ (1 + α) + ‖y - x‖ * (H * ‖y - x‖ ^ α) := by
      apply add_le_add ((herr y).trans (mul_le_mul_of_nonneg_left hpow hC))
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hl (hb y x) (norm_nonneg _) (norm_nonneg _)
    _ = (C + H) * ‖y - x‖ ^ (1 + α) := by
      rw [mul_left_comm ‖y - x‖ H, hp]
      ring
theorem contDiff_two_of_derivative_fields
    (f : E → F) (g : E → E →L[ℝ] F) (h : E → E →L[ℝ] E →L[ℝ] F)
    (hf : ∀ x, HasFDerivAt f (g x) x)
    (hg : ∀ x, HasFDerivAt g (h x) x) (hh : Continuous h) :
    ContDiff ℝ 2 f := by
  change ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f
  apply contDiff_succ_iff_fderiv.mpr
  refine ⟨fun x ↦ (hf x).differentiableAt, ?_, ?_⟩
  · intro hn
    norm_num at hn
  · have he : fderiv ℝ f = g := funext (fun x ↦ (hf x).fderiv)
    rw [he]
    exact contDiff_one_iff_hasFDerivAt.mpr ⟨h, hh, hg⟩
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftBoundary ===
section
noncomputable section
open Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem eq_boundary_of_scale_error (ℓ : E →L[ℝ] ℝ) (s b : E → ℝ)
    {α C : ℝ} (hα : 0 < α) (herr : ∀ y, |s y - b y| ≤ C * |ℓ y| ^ α)
    {x : E} (hx : ℓ x = 0) : s x = b x := by
  have he := herr x
  rw [hx, abs_zero, Real.zero_rpow hα.ne', mul_zero] at he
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm he (abs_nonneg _)))
omit [NormedSpace ℝ E] in
theorem holder_smul_fixed {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : E → ℝ) {α H : ℝ}
    (hb : ∀ x y, |b x - b y| ≤ H * ‖x - y‖ ^ α)
    (T : F) (hT : ‖T‖ ≤ 1) (x y : E) :
    ‖b x • T - b y • T‖ ≤ H * ‖x - y‖ ^ α := by
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |b x - b y| * 1 := mul_le_mul_of_nonneg_left hT (abs_nonneg _)
    _ ≤ _ := by simpa only [mul_one] using hb x y
theorem hasFDerivAt_quadraticLift_boundary
    (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) (s : E → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hs : ∀ y, |s y| ≤ M)
    {x : E} (hx : ℓ x = 0) :
    HasFDerivAt (fun y ↦ (ℓ y) ^ 2 / 2 * s y) (0 : E →L[ℝ] ℝ) x := by
  apply hasFDerivAt_of_holder_remainder _ _ _ (α := 1) (C := M / 2) (by norm_num)
  filter_upwards with y
  have hl : |ℓ y| ≤ ‖y - x‖ := by
    simpa only [hx, sub_zero] using abs_linear_height_sub_le ℓ hℓ y x
  have hsquare : (ℓ y) ^ 2 ≤ ‖y - x‖ ^ 2 := by
    have hh := mul_le_mul hl hl (abs_nonneg (ℓ y)) (norm_nonneg (y - x))
    nlinarith [sq_abs (ℓ y)]
  have hq : 0 ≤ (ℓ y) ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
  simp only [hx, zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_mul, sub_zero,
    zero_apply, Real.norm_eq_abs, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two,
    abs_mul, abs_of_nonneg hq]
  have hmul := mul_le_mul_of_nonneg_left (hs y) hq
  have hmul' := mul_le_mul_of_nonneg_right hsquare hM
  nlinarith
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftContinuous ===
section
noncomputable section
open Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem continuous_of_real_holder_bound (f : E → F) {α C : ℝ} (hα : 0 < α)
    (hb : ∀ x y, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  change Tendsto f (𝓝 x) (𝓝 (f x))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun y : E ↦ C * ‖y - x‖ ^ α) :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const
      (fun _ ↦ Or.inr hα.le))
  have ht : Tendsto (fun y : E ↦ C * ‖y - x‖ ^ α) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero] using hc.tendsto x
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ hb y x) ht
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftNorms ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance liftDualNormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance liftDualNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance liftBilinearNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance liftBilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
public def crossJetMap (ℓ : E →L[ℝ] ℝ) :
    (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)).flip ℓ +
    ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ) ℓ
@[simp] theorem crossJetMap_apply (ℓ D : E →L[ℝ] ℝ) :
    crossJetMap ℓ D = D.smulRight ℓ + ℓ.smulRight D := rfl
theorem norm_crossJetMap_apply_le (ℓ D : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) :
    ‖crossJetMap ℓ D‖ ≤ 2 * ‖D‖ := by
  rw [crossJetMap_apply]
  have ht := norm_add_le (D.smulRight ℓ) (ℓ.smulRight D)
  rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply] at ht
  nlinarith [mul_le_mul_of_nonneg_left hℓ (norm_nonneg D)]
theorem norm_crossJetMap_le (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) :
    ‖crossJetMap ℓ‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  exact fun D ↦ norm_crossJetMap_apply_le ℓ D hℓ
theorem norm_normalTensor_le (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) :
    ‖ℓ.smulRight ℓ‖ ≤ 1 := by
  rw [ContinuousLinearMap.norm_smulRight_apply]
  nlinarith [norm_nonneg ℓ]
theorem norm_liftFirstJet_sub_le (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) (x : E) (b : ℝ) :
    ‖liftFirstJet ℓ s D x - ℓ x • (b • ℓ)‖ ≤
      |ℓ x| * |s x - b| + (ℓ x) ^ 2 / 2 * ‖D x‖ := by
  have he : liftFirstJet ℓ s D x - ℓ x • (b • ℓ) =
      (ℓ x * (s x - b)) • ℓ + ((ℓ x) ^ 2 / 2) • D x := by
    ext v
    simp only [liftFirstJet, sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  have hq : 0 ≤ (ℓ x) ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hq]
  have ht := mul_le_mul_of_nonneg_left hℓ
    (mul_nonneg (abs_nonneg (ℓ x)) (abs_nonneg (s x - b)))
  exact add_le_add (by simpa only [mul_one] using ht) le_rfl
theorem norm_liftSecondJet_sub_le (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (DD : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) (b : ℝ) :
    ‖liftSecondJet ℓ s D DD x - b • ℓ.smulRight ℓ‖ ≤
      |s x - b| + 2 * |ℓ x| * ‖D x‖ + (ℓ x) ^ 2 / 2 * ‖DD x‖ := by
  have he : liftSecondJet ℓ s D DD x - b • ℓ.smulRight ℓ =
      (s x - b) • ℓ.smulRight ℓ + (ℓ x) • crossJetMap ℓ (D x) +
        ((ℓ x) ^ 2 / 2) • DD x := by
    ext v w
    simp only [liftSecondJet, crossJetMap_apply, sub_apply, add_apply, smul_apply,
      smul_eq_mul, ContinuousLinearMap.smulRight_apply]
    ring
  rw [he]
  have ht := norm_add_le ((s x - b) • ℓ.smulRight ℓ + (ℓ x) • crossJetMap ℓ (D x))
    (((ℓ x) ^ 2 / 2) • DD x)
  have ht' := norm_add_le ((s x - b) • ℓ.smulRight ℓ) ((ℓ x) • crossJetMap ℓ (D x))
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at ht'
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))] at ht
  have h1 := mul_le_mul_of_nonneg_left (norm_normalTensor_le ℓ hℓ) (abs_nonneg (s x - b))
  have h2 := mul_le_mul_of_nonneg_left (norm_crossJetMap_apply_le ℓ (D x) hℓ) (abs_nonneg (ℓ x))
  nlinarith
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftThird ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance thirdDualNormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance thirdDualNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance thirdBilinearNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdBilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdTrilinearNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdTrilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem differentiableAt_liftSecondJet
    (ℓ : E →L[ℝ] ℝ) (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (DD : E → E →L[ℝ] E →L[ℝ] ℝ)
    (DDD : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (x : E) (hs : HasFDerivAt s (D x) x)
    (hD : HasFDerivAt D (DD x) x) (hDD : HasFDerivAt DD (DDD x) x) :
    DifferentiableAt ℝ (liftSecondJet ℓ s D DD) x := by
  have h1 := hs.smul_const (ℓ.smulRight ℓ)
  have h2 := ℓ.hasFDerivAt.smul ((crossJetMap ℓ).hasFDerivAt.comp x hD)
  have h3 := (hasFDerivAt_halfSquare ℓ x).smul hDD
  convert! ((h1.add h2).add h3).differentiableAt using 1
theorem norm_fderiv_liftSecondJet_le
    (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (DD : E → E →L[ℝ] E →L[ℝ] ℝ)
    (DDD : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (x : E) (hs : HasFDerivAt s (D x) x)
    (hD : HasFDerivAt D (DD x) x) (hDD : HasFDerivAt DD (DDD x) x) :
    ‖fderiv ℝ (liftSecondJet ℓ s D DD) x‖ ≤
      3 * ‖D x‖ + 3 * |ℓ x| * ‖DD x‖ + (ℓ x) ^ 2 / 2 * ‖DDD x‖ := by
  let P := ℓ.smulRight ℓ
  let Q := crossJetMap ℓ
  let T1 := (D x).smulRight P
  let T2 := ℓ x • Q.comp (DD x) + ℓ.smulRight (Q (D x))
  let T3 := ((ℓ x) ^ 2 / 2) • DDD x + (ℓ x • ℓ).smulRight (DD x)
  have h1 : HasFDerivAt (fun y ↦ s y • P) T1 x := hs.smul_const P
  have h2 : HasFDerivAt (fun y ↦ ℓ y • Q (D y)) T2 x := by
    exact ℓ.hasFDerivAt.smul (Q.hasFDerivAt.comp x hD)
  have h3 : HasFDerivAt (fun y ↦ ((ℓ y) ^ 2 / 2) • DD y) T3 x := by
    exact (hasFDerivAt_halfSquare ℓ x).smul hDD
  have hall : HasFDerivAt (liftSecondJet ℓ s D DD) (T1 + T2 + T3) x := by
    convert! (h1.add h2).add h3 using 1
  rw [hall.fderiv]
  have hT1 : ‖T1‖ ≤ ‖D x‖ := by
    dsimp only [T1]
    rw [ContinuousLinearMap.norm_smulRight_apply]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (norm_normalTensor_le ℓ hℓ) (norm_nonneg (D x))
  have hQDD : ‖Q.comp (DD x)‖ ≤ 2 * ‖DD x‖ :=
    (ContinuousLinearMap.opNorm_comp_le Q (DD x)).trans
      (mul_le_mul_of_nonneg_right (norm_crossJetMap_le ℓ hℓ) (norm_nonneg (DD x)))
  have hT2 : ‖T2‖ ≤ 2 * |ℓ x| * ‖DD x‖ + 2 * ‖D x‖ := by
    have ht := norm_add_le (ℓ x • Q.comp (DD x)) (ℓ.smulRight (Q (D x)))
    rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply] at ht
    have ha := mul_le_mul_of_nonneg_left hQDD (abs_nonneg (ℓ x))
    have hb : ‖ℓ‖ * ‖Q (D x)‖ ≤ 2 * ‖D x‖ := by
      calc
        _ ≤ 1 * ‖Q (D x)‖ := mul_le_mul_of_nonneg_right hℓ (norm_nonneg _)
        _ ≤ 2 * ‖D x‖ := by simpa only [one_mul] using norm_crossJetMap_apply_le ℓ (D x) hℓ
    dsimp only [T2]
    nlinarith
  have hT3 : ‖T3‖ ≤ (ℓ x) ^ 2 / 2 * ‖DDD x‖ + |ℓ x| * ‖DD x‖ := by
    have ht := norm_add_le (((ℓ x) ^ 2 / 2) • DDD x) ((ℓ x • ℓ).smulRight (DD x))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num)),
      ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs] at ht
    have hh := mul_le_mul_of_nonneg_left hℓ (abs_nonneg (ℓ x))
    have hh' := mul_le_mul_of_nonneg_right hh (norm_nonneg (DD x))
    dsimp only [T3]
    nlinarith
  have ht := norm_add_le (T1 + T2) T3
  have ht' := norm_add_le T1 T2
  linarith
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftScale ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance scaleDualNormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance scaleDualNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance scaleBilinearNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance scaleBilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance scaleTrilinearNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance scaleTrilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem height_rpow_cancel_one {t : ℝ} (ht : 0 < t) (a : ℝ) :
    t * t ^ (a - 1) = t ^ a := by
  rw [Real.rpow_sub_one ht.ne']
  field_simp
theorem height_rpow_cancel_two {t : ℝ} (ht : 0 < t) (a : ℝ) :
    t ^ 2 * t ^ (a - 2) = t ^ a := by
  calc
    _ = t ^ (2 : ℝ) * t ^ (a - 2) := by rw [Real.rpow_two]
    _ = t ^ ((2 : ℝ) + (a - 2)) := (Real.rpow_add ht _ _).symm
    _ = t ^ a := by congr 1; ring
theorem liftFirstJet_scale_error (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ) (x : E) (b : ℝ)
    {α C0 C1 : ℝ} (ht : ℓ x ≠ 0)
    (h0 : |s x - b| ≤ C0 * |ℓ x| ^ α)
    (h1 : ‖D x‖ ≤ C1 * |ℓ x| ^ (α - 1)) :
    ‖liftFirstJet ℓ s D x - ℓ x • (b • ℓ)‖ ≤
      (C0 + C1 / 2) * |ℓ x| ^ (1 + α) := by
  have htpos : 0 < |ℓ x| := abs_pos.mpr ht
  have ha := mul_le_mul_of_nonneg_left h0 (abs_nonneg (ℓ x))
  have hb := mul_le_mul_of_nonneg_left h1 (div_nonneg (sq_nonneg (ℓ x)) (by norm_num : (0 : ℝ) ≤ 2))
  have hp0 : |ℓ x| * |ℓ x| ^ α = |ℓ x| ^ (1 + α) := by
    rw [Real.rpow_add htpos, Real.rpow_one]
  have hp1 : (ℓ x) ^ 2 * |ℓ x| ^ (α - 1) = |ℓ x| ^ (1 + α) := by
    rw [← sq_abs (ℓ x)]
    convert height_rpow_cancel_two htpos (1 + α) using 1 ; congr 1 ; ring_nf
  have hraw := norm_liftFirstJet_sub_le ℓ hℓ s D x b
  calc
    _ ≤ |ℓ x| * (C0 * |ℓ x| ^ α) + (ℓ x) ^ 2 / 2 * (C1 * |ℓ x| ^ (α - 1)) :=
      hraw.trans (add_le_add ha hb)
    _ = _ := by
      calc
        _ = C0 * (|ℓ x| * |ℓ x| ^ α) + C1 / 2 * ((ℓ x) ^ 2 * |ℓ x| ^ (α - 1)) := by ring
        _ = _ := by rw [hp0, hp1]; ring
theorem liftSecondJet_scale_error (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (DD : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) (b : ℝ)
    {α C0 C1 C2 : ℝ} (ht : ℓ x ≠ 0)
    (h0 : |s x - b| ≤ C0 * |ℓ x| ^ α)
    (h1 : ‖D x‖ ≤ C1 * |ℓ x| ^ (α - 1))
    (h2 : ‖DD x‖ ≤ C2 * |ℓ x| ^ (α - 2)) :
    ‖liftSecondJet ℓ s D DD x - b • ℓ.smulRight ℓ‖ ≤
      (C0 + 2 * C1 + C2 / 2) * |ℓ x| ^ α := by
  have htpos : 0 < |ℓ x| := abs_pos.mpr ht
  have h1' := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg (ℓ x)))
  have h2' := mul_le_mul_of_nonneg_left h2 (div_nonneg (sq_nonneg (ℓ x)) (by norm_num : (0 : ℝ) ≤ 2))
  have hp1 := height_rpow_cancel_one htpos α
  have hp2 : (ℓ x) ^ 2 * |ℓ x| ^ (α - 2) = |ℓ x| ^ α := by
    rw [← sq_abs (ℓ x)]
    exact height_rpow_cancel_two htpos α
  calc
    _ ≤ C0 * |ℓ x| ^ α + 2 * |ℓ x| * (C1 * |ℓ x| ^ (α - 1)) +
        (ℓ x) ^ 2 / 2 * (C2 * |ℓ x| ^ (α - 2)) :=
      (norm_liftSecondJet_sub_le ℓ hℓ s D DD x b).trans (add_le_add (add_le_add h0 h1') h2')
    _ = _ := by
      calc
        _ = C0 * |ℓ x| ^ α + 2 * C1 * (|ℓ x| * |ℓ x| ^ (α - 1)) +
            C2 / 2 * ((ℓ x) ^ 2 * |ℓ x| ^ (α - 2)) := by ring
        _ = _ := by rw [hp1, hp2]; ring
theorem liftSecondJet_derivative_scale_bound (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1)
    (s : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (DD : E → E →L[ℝ] E →L[ℝ] ℝ)
    (DDD : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (x : E) {α C1 C2 C3 : ℝ} (ht : ℓ x ≠ 0)
    (hs : HasFDerivAt s (D x) x) (hD : HasFDerivAt D (DD x) x)
    (hDD : HasFDerivAt DD (DDD x) x)
    (h1 : ‖D x‖ ≤ C1 * |ℓ x| ^ (α - 1))
    (h2 : ‖DD x‖ ≤ C2 * |ℓ x| ^ (α - 2))
    (h3 : ‖DDD x‖ ≤ C3 * |ℓ x| ^ (α - 3)) :
    ‖fderiv ℝ (liftSecondJet ℓ s D DD) x‖ ≤
      (3 * C1 + 3 * C2 + C3 / 2) * |ℓ x| ^ (α - 1) := by
  have htpos : 0 < |ℓ x| := abs_pos.mpr ht
  have ha := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3)
  have hb := mul_le_mul_of_nonneg_left h2
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (abs_nonneg (ℓ x)))
  have hc := mul_le_mul_of_nonneg_left h3
    (div_nonneg (sq_nonneg (ℓ x)) (by norm_num : (0 : ℝ) ≤ 2))
  have hp1 : |ℓ x| * |ℓ x| ^ (α - 2) = |ℓ x| ^ (α - 1) := by
    convert height_rpow_cancel_one htpos (α - 1) using 1 ; congr 1 ; ring_nf
  have hp2 : (ℓ x) ^ 2 * |ℓ x| ^ (α - 3) = |ℓ x| ^ (α - 1) := by
    rw [← sq_abs (ℓ x)]
    convert height_rpow_cancel_two htpos (α - 1) using 1 ; congr 1 ; ring_nf
  calc
    _ ≤ 3 * (C1 * |ℓ x| ^ (α - 1)) +
        3 * |ℓ x| * (C2 * |ℓ x| ^ (α - 2)) +
        (ℓ x) ^ 2 / 2 * (C3 * |ℓ x| ^ (α - 3)) :=
      (norm_fderiv_liftSecondJet_le ℓ hℓ s D DD DDD x hs hD hDD).trans
        (add_le_add (add_le_add ha hb) hc)
    _ = _ := by
      calc
        _ = 3 * C1 * |ℓ x| ^ (α - 1) +
            3 * C2 * (|ℓ x| * |ℓ x| ^ (α - 2)) +
            C3 / 2 * ((ℓ x) ^ 2 * |ℓ x| ^ (α - 3)) := by ring
        _ = _ := by rw [hp1, hp2]; ring
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftAssembly ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance assemblyDualGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance assemblyDualSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance assemblyBilinearGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance assemblyBilinearSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance assemblyTrilinearGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance assemblyTrilinearSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
public structure BoundaryLiftRegularization (ℓ : E →L[ℝ] ℝ) (α : ℝ) where
  s : E → ℝ
  b : E → ℝ
  D : E → E →L[ℝ] ℝ
  DD : E → E →L[ℝ] E →L[ℝ] ℝ
  DDD : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ
  M : ℝ
  H : ℝ
  C0 : ℝ
  C1 : ℝ
  C2 : ℝ
  C3 : ℝ
  nonneg_M : 0 ≤ M
  nonneg_H : 0 ≤ H
  nonneg_C0 : 0 ≤ C0
  nonneg_C1 : 0 ≤ C1
  nonneg_C2 : 0 ≤ C2
  nonneg_C3 : 0 ≤ C3
  bounded : ∀ x, |s x| ≤ M
  holder : ∀ x y, |b x - b y| ≤ H * ‖x - y‖ ^ α
  error : ∀ x, |s x - b x| ≤ C0 * |ℓ x| ^ α
  deriv_s : ∀ x, ℓ x ≠ 0 → HasFDerivAt s (D x) x
  deriv_D : ∀ x, ℓ x ≠ 0 → HasFDerivAt D (DD x) x
  deriv_DD : ∀ x, ℓ x ≠ 0 → HasFDerivAt DD (DDD x) x
  bound_D : ∀ x, ℓ x ≠ 0 → ‖D x‖ ≤ C1 * |ℓ x| ^ (α - 1)
  bound_DD : ∀ x, ℓ x ≠ 0 → ‖DD x‖ ≤ C2 * |ℓ x| ^ (α - 2)
  bound_DDD : ∀ x, ℓ x ≠ 0 → ‖DDD x‖ ≤ C3 * |ℓ x| ^ (α - 3)
namespace BoundaryLiftRegularization
variable {ℓ : E →L[ℝ] ℝ} {α : ℝ}
public def value (a : BoundaryLiftRegularization ℓ α) (x : E) : ℝ := (ℓ x) ^ 2 / 2 * a.s x
public def first (a : BoundaryLiftRegularization ℓ α) := liftFirstJet ℓ a.s a.D
public def second (a : BoundaryLiftRegularization ℓ α) := liftSecondJet ℓ a.s a.D a.DD
public def holderConstant (a : BoundaryLiftRegularization ℓ α) : ℝ :=
  (3 * a.C1 + 3 * a.C2 + a.C3 / 2) +
    (a.C0 + 2 * a.C1 + a.C2 / 2) * ((2 : ℝ) ^ α + (3 : ℝ) ^ α) + a.H
theorem hasFDerivAt_value (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (x : E) : HasFDerivAt a.value (a.first x) x := by
  by_cases hx : ℓ x = 0
  · have h := hasFDerivAt_quadraticLift_boundary ℓ hℓ a.s a.nonneg_M a.bounded hx
    change HasFDerivAt (fun y ↦ (ℓ y) ^ 2 / 2 * a.s y) (liftFirstJet ℓ a.s a.D x) x
    rw [liftFirstJet_boundary ℓ a.s a.D hx]
    exact h
  · exact hasFDerivAt_quadraticLift ℓ a.s a.D x (a.deriv_s x hx)
theorem first_error (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) (x : E) :
    ‖a.first x - ℓ x • (a.b x • ℓ)‖ ≤ (a.C0 + a.C1 / 2) * |ℓ x| ^ (1 + α) := by
  by_cases hx : ℓ x = 0
  · simp [BoundaryLiftRegularization.first, hx,
      Real.zero_rpow (by linarith : 1 + α ≠ 0)]
  · exact liftFirstJet_scale_error ℓ hℓ a.s a.D x (a.b x) hx
      (a.error x) (a.bound_D x hx)
theorem hasFDerivAt_first (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) (x : E) : HasFDerivAt a.first (a.second x) x := by
  by_cases hx : ℓ x = 0
  · have hb := eq_boundary_of_scale_error ℓ a.s a.b hα a.error hx
    have hd := hasFDerivAt_boundary_firstJet ℓ hℓ a.first (fun y ↦ a.b y • ℓ)
      hα (add_nonneg a.nonneg_C0 (div_nonneg a.nonneg_C1 (by norm_num)))
      a.nonneg_H (holder_smul_fixed a.b a.holder ℓ hℓ) (a.first_error hℓ hα) hx
    convert! hd using 1
    ext v w
    simp [BoundaryLiftRegularization.second, liftSecondJet_boundary ℓ a.s a.D a.DD hx, hb,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  · exact hasFDerivAt_liftFirstJet ℓ a.s a.D a.DD x (a.deriv_s x hx) (a.deriv_D x hx)
theorem second_error (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) (x : E) :
    ‖a.second x - a.b x • ℓ.smulRight ℓ‖ ≤
      (a.C0 + 2 * a.C1 + a.C2 / 2) * |ℓ x| ^ α := by
  by_cases hx : ℓ x = 0
  · have hb := eq_boundary_of_scale_error ℓ a.s a.b hα a.error hx
    simp [BoundaryLiftRegularization.second, hb, hx,
      Real.zero_rpow hα.ne']
  · exact liftSecondJet_scale_error ℓ hℓ a.s a.D a.DD x (a.b x) hx
      (a.error x) (a.bound_D x hx) (a.bound_DD x hx)
theorem second_holder (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) (hαone : α < 1) (x y : E) :
    ‖a.second x - a.second y‖ ≤ a.holderConstant * ‖x - y‖ ^ α := by
  apply holder_of_boundary_jet_and_derivative ℓ hℓ a.second
    (fun z ↦ a.b z • ℓ.smulRight ℓ) hα hαone
    (add_nonneg (add_nonneg a.nonneg_C0 (mul_nonneg (by norm_num) a.nonneg_C1))
      (div_nonneg a.nonneg_C2 (by norm_num))) a.nonneg_H
    (add_nonneg (add_nonneg (mul_nonneg (by norm_num) a.nonneg_C1)
      (mul_nonneg (by norm_num) a.nonneg_C2)) (div_nonneg a.nonneg_C3 (by norm_num)))
    (a.second_error hℓ hα)
    (holder_smul_fixed a.b a.holder (ℓ.smulRight ℓ) (norm_normalTensor_le ℓ hℓ))
  · intro z hz
    exact differentiableAt_liftSecondJet ℓ a.s a.D a.DD a.DDD z
      (a.deriv_s z hz) (a.deriv_D z hz) (a.deriv_DD z hz)
  · intro z hz
    exact liftSecondJet_derivative_scale_bound ℓ hℓ a.s a.D a.DD a.DDD z hz
      (a.deriv_s z hz) (a.deriv_D z hz) (a.deriv_DD z hz)
      (a.bound_D z hz) (a.bound_DD z hz) (a.bound_DDD z hz)
theorem contDiff_value (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) (hαone : α < 1) : ContDiff ℝ 2 a.value := by
  exact contDiff_two_of_derivative_fields a.value a.first a.second
    (a.hasFDerivAt_value hℓ) (a.hasFDerivAt_first hℓ hα)
    (continuous_of_real_holder_bound a.second hα (a.second_holder hℓ hα hαone))
theorem fderiv_value (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1) :
    fderiv ℝ a.value = a.first := funext (fun x ↦ (a.hasFDerivAt_value hℓ x).fderiv)
theorem fderiv_fderiv_value (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) : fderiv ℝ (fderiv ℝ a.value) = a.second := by
  rw [a.fderiv_value hℓ]
  exact funext (fun x ↦ (a.hasFDerivAt_first hℓ hα x).fderiv)
end BoundaryLiftRegularization
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftGeometry ===
section
noncomputable section
open InnerProductSpace
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def normalProjectionMap (e : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ e).smulRight e
omit [FiniteDimensional ℝ E] in
theorem normalProjection_eq_half (e : E) (he : ‖e‖ = 1) (x : E) :
    normalProjection e x = (1 / 2 : ℝ) • (x + normalReflection e x) := by
  rw [normalReflection_apply e x he]
  dsimp only [normalProjection]
  module
omit [FiniteDimensional ℝ E] in
theorem norm_normalProjection_le (e : E) (he : ‖e‖ = 1) (x : E) :
    ‖normalProjection e x‖ ≤ ‖x‖ := by
  rw [normalProjection_eq_half e he, norm_smul, Real.norm_eq_abs]
  have hn : ‖normalReflection e x‖ = ‖x‖ := (normalReflection e).norm_map x
  have ht := norm_add_le x (normalReflection e x)
  rw [hn] at ht
  norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith
public def normalRegularizationMap (e : E) : E →L[ℝ] ℝ × E :=
  (innerSL ℝ e).prod (normalProjectionMap e)
omit [FiniteDimensional ℝ E] in
@[simp] theorem normalRegularizationMap_apply (e x : E) :
    normalRegularizationMap e x = (inner ℝ e x, normalProjection e x) := rfl
omit [FiniteDimensional ℝ E] in
theorem norm_normalRegularizationMap_le (e : E) (he : ‖e‖ = 1) :
    ‖normalRegularizationMap e‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [normalRegularizationMap_apply, Prod.norm_def, max_le_iff, one_mul]
  constructor
  · simpa only [Real.norm_eq_abs, he, one_mul] using abs_real_inner_le_norm e x
  · exact norm_normalProjection_le e he x
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftPullback ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
variable {E F G : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
local instance pullFGGroup : NormedAddCommGroup (F →L[ℝ] G) := inferInstance
local instance pullFGSpace : NormedSpace ℝ (F →L[ℝ] G) := inferInstance
local instance pullEGGroup : NormedAddCommGroup (E →L[ℝ] G) := inferInstance
local instance pullEGSpace : NormedSpace ℝ (E →L[ℝ] G) := inferInstance
local instance pullFFGGroup : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullFFGSpace : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullEEGGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] G) := inferInstance
local instance pullEEGSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] G) := inferInstance
local instance pullEFGGroup : NormedAddCommGroup (E →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullEFGSpace : NormedSpace ℝ (E →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullFFFGGroup : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullFFFGSpace : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] F →L[ℝ] G) := inferInstance
local instance pullEEEGGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] G) := inferInstance
local instance pullEEEGSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] G) := inferInstance
public def precomposeJet (L : E →L[ℝ] F) : (F →L[ℝ] G) →L[ℝ] (E →L[ℝ] G) :=
  (ContinuousLinearMap.compL ℝ E F G).flip L
theorem norm_precomposeJet_apply (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    (T : F →L[ℝ] G) : ‖precomposeJet L T‖ ≤ ‖T‖ := by
  exact (ContinuousLinearMap.opNorm_comp_le T L).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (norm_nonneg T))
theorem norm_precomposeJet (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) :
    ‖precomposeJet (G := G) L‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro T
  simpa only [one_mul] using norm_precomposeJet_apply L hL T
public def precomposeSecondJet (L : E →L[ℝ] F) :
    (F →L[ℝ] F →L[ℝ] G) →L[ℝ] (E →L[ℝ] E →L[ℝ] G) :=
  (ContinuousLinearMap.compL ℝ E (F →L[ℝ] G) (E →L[ℝ] G) (precomposeJet L)).comp
    (precomposeJet L)
theorem norm_precomposeSecondJet_apply (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    (T : F →L[ℝ] F →L[ℝ] G) : ‖precomposeSecondJet L T‖ ≤ ‖T‖ := by
  calc
    _ ≤ ‖precomposeJet L‖ * ‖T.comp L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖T.comp L‖ := mul_le_mul_of_nonneg_right (norm_precomposeJet L hL) (norm_nonneg _)
    _ ≤ ‖T‖ := by
      rw [one_mul]
      exact (ContinuousLinearMap.opNorm_comp_le T L).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (norm_nonneg T))
theorem norm_precomposeSecondJet (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) :
    ‖precomposeSecondJet (G := G) L‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro T
  simpa only [one_mul] using norm_precomposeSecondJet_apply L hL T
public def precomposeThirdJet (L : E →L[ℝ] F) (T : F →L[ℝ] F →L[ℝ] F →L[ℝ] G) :
    E →L[ℝ] E →L[ℝ] E →L[ℝ] G := (precomposeSecondJet L).comp (T.comp L)
theorem norm_precomposeThirdJet (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    (T : F →L[ℝ] F →L[ℝ] F →L[ℝ] G) : ‖precomposeThirdJet L T‖ ≤ ‖T‖ := by
  calc
    _ ≤ ‖precomposeSecondJet (G := G) L‖ * ‖T.comp L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖T.comp L‖ := mul_le_mul_of_nonneg_right (norm_precomposeSecondJet L hL) (norm_nonneg _)
    _ ≤ ‖T‖ := by
      rw [one_mul]
      exact (ContinuousLinearMap.opNorm_comp_le T L).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (norm_nonneg T))
theorem hasFDerivAt_precomposeFirstJet (L : E →L[ℝ] F)
    (D : F → F →L[ℝ] G) (DD : F → F →L[ℝ] F →L[ℝ] G)
    (x : E) (hD : HasFDerivAt D (DD (L x)) (L x)) :
    HasFDerivAt (fun y ↦ precomposeJet L (D (L y))) (precomposeSecondJet L (DD (L x))) x := by
  exact (precomposeJet L).hasFDerivAt.comp x (hD.comp x L.hasFDerivAt)
theorem hasFDerivAt_precomposeSecondJet (L : E →L[ℝ] F)
    (DD : F → F →L[ℝ] F →L[ℝ] G) (DDD : F → F →L[ℝ] F →L[ℝ] F →L[ℝ] G)
    (x : E) (hDD : HasFDerivAt DD (DDD (L x)) (L x)) :
    HasFDerivAt (fun y ↦ precomposeSecondJet L (DD (L y)))
      (precomposeThirdJet L (DDD (L x))) x := by
  exact (precomposeSecondJet L).hasFDerivAt.comp x (hDD.comp x L.hasFDerivAt)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.KernelIntegral ===
section
noncomputable section
open _root_.MeasureTheory Set
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Green
variable {E A F : Type 0} {T : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace T] [CompactSpace T] [T2Space T] [SecondCountableTopology T]
  [MeasurableSpace T] [BorelSpace T] {μ : Measure T} [IsFiniteMeasure μ]
omit [CompleteSpace F] in
theorem hasFDerivAt_weighted_kernel_integral {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (K : E × A → F)
    (hK : ContDiffOn ℝ ∞ K Ω) (s : T → A) (hs : Continuous s)
    (w : T → ℝ) (hw : Continuous w)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ t, w t • K (y, s t) ∂μ)
      (∫ t, w t • OAI.Analysis.PDE.Green.partialFirstDerivative K (x, s t) ∂μ) x := by
  have hmap : Continuous (fun p : E × T => (p.1, s p.2)) :=
    continuous_fst.prodMk (hs.comp continuous_snd)
  have hmaps : MapsTo (fun p : E × T => (p.1, s p.2)) (U ×ˢ univ) Ω :=
    fun p hp => hdom p.1 hp.1 p.2
  have hcont : ContinuousOn (fun p : E × T => w p.2 • K (p.1, s p.2)) (U ×ˢ univ) :=
    (hw.comp continuous_snd).continuousOn.smul (hK.continuousOn.comp hmap.continuousOn hmaps)
  have hd (y : E) (hy : y ∈ U) (t : T) :
      HasFDerivAt (fun z => w t • K (z, s t)) (w t • OAI.Analysis.PDE.Green.partialFirstDerivative K (y, s t)) y :=
    (OAI.Analysis.PDE.Green.hasFDerivAt_first_section hΩ hK y (s t) (hdom y hy t)).const_smul (w t)
  have hdcont : ContinuousOn (fun p : E × T =>
      fderiv ℝ (fun z => w p.2 • K (z, s p.2)) p.1) (U ×ˢ univ) := by
    apply ((hw.comp continuous_snd).continuousOn.smul
      ((OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK).continuousOn.comp hmap.continuousOn hmaps)).congr
    intro p hp
    exact (hd p.1 hp.1 p.2).fderiv
  have h := OAI.Analysis.Calculus.Quaternion.hasFDerivAt_integral_compact hU (fun y t => w t • K (y, s t)) hx hcont hdcont
    (fun y hy t => (hd y hy t).differentiableAt) (μ := μ)
  have he : (fun t => fderiv ℝ (fun y => w t • K (y, s t)) x) =
      (fun t => w t • OAI.Analysis.PDE.Green.partialFirstDerivative K (x, s t)) := funext fun t => (hd x hx t).fderiv
  rw [he] at h
  exact h
theorem contDiffOn_weighted_kernel_integral_nat (n : ℕ) {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (K : E × A → F)
    (hK : ContDiffOn ℝ ∞ K Ω) (s : T → A) (hs : Continuous s)
    (w : T → ℝ) (hw : Continuous w)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) :
    ContDiffOn ℝ n (fun y => ∫ t, w t • K (y, s t) ∂μ) U := by
  induction n generalizing F with
  | zero =>
    apply contDiffOn_zero.mpr
    intro x hx
    exact (hasFDerivAt_weighted_kernel_integral hU hΩ K hK s hs w hw hdom hx).continuousAt.continuousWithinAt
  | succ n ih =>
    have hd : DifferentiableOn ℝ (fun y => ∫ t, w t • K (y, s t) ∂μ) U := fun x hx =>
      (hasFDerivAt_weighted_kernel_integral hU hΩ K hK s hs w hw hdom hx).differentiableAt.differentiableWithinAt
    have hid := ih (OAI.Analysis.PDE.Green.partialFirstDerivative K) (OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK)
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨hd, by simp, ?_⟩
    apply hid.congr
    intro x hx
    exact (hasFDerivAt_weighted_kernel_integral hU hΩ K hK s hs w hw hdom hx).fderiv
theorem contDiffOn_weighted_kernel_integral {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (K : E × A → F)
    (hK : ContDiffOn ℝ ∞ K Ω) (s : T → A) (hs : Continuous s)
    (w : T → ℝ) (hw : Continuous w)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) :
    ContDiffOn ℝ ∞ (fun y => ∫ t, w t • K (y, s t) ∂μ) U := by
  rw [contDiffOn_infty]
  intro n
  exact contDiffOn_weighted_kernel_integral_nat n hU hΩ K hK s hs w hw hdom
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.AffineDerivatives ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem iteratedFDeriv_affine_scalar (f : E → F) {t : ℝ} (ht : t ≠ 0)
    (z x : E) (n : ℕ) :
    iteratedFDeriv ℝ n (fun y => f (t • y + z)) x =
      t ^ n • iteratedFDeriv ℝ n f (t • x + z) := by
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse
    (t • ContinuousLinearMap.id ℝ E) (t⁻¹ • ContinuousLinearMap.id ℝ E)
    (fun y => by simp [smul_smul, ht]) (fun y => by simp [smul_smul, ht])
  have hi := L.iteratedFDerivWithin_comp_right (fun y => f (y + z))
    uniqueDiffOn_univ (mem_univ (L x)) n
  simp only [preimage_univ, iteratedFDerivWithin_univ] at hi
  change iteratedFDeriv ℝ n ((fun y => f (y + z)) ∘ L) x = _
  rw [hi, iteratedFDeriv_comp_add_right]
  ext v
  change iteratedFDeriv ℝ n f (t • x + z) (fun i => t • v i) =
    (t ^ n) • iteratedFDeriv ℝ n f (t • x + z) v
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ n f (t • x + z)).map_smul_univ (fun _ => t) v
theorem norm_iteratedFDeriv_affine_scalar (f : E → F) {t : ℝ} (ht : t ≠ 0)
    (z x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f (t • y + z)) x‖ =
      |t| ^ n * ‖iteratedFDeriv ℝ n f (t • x + z)‖ := by
  rw [iteratedFDeriv_affine_scalar f ht z x n, norm_smul, Real.norm_eq_abs, abs_pow]
theorem norm_iteratedFDeriv_sub_const (f : E → F) (c : F) (x : E) {n : ℕ} (hn : n ≠ 0) :
    ‖iteratedFDeriv ℝ n (fun y => f y - c) x‖ = ‖iteratedFDeriv ℝ n f x‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv]
  congr 2
  funext y
  exact fderiv_sub_const c
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftRegularization ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
public def boundaryMollifier (m : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩
public def regularizedTrace {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ y, (boundaryMollifier m).normed volume y * h (x - t • y)
theorem integrable_regularizedTrace {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : Continuous h)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun y ↦ (boundaryMollifier m).normed volume y * h (x - t • y)) := by
  have hc : Continuous (fun y : EuclideanSpace ℝ (Fin m) ↦ h (x - t • y)) :=
    hh.comp (continuous_const.sub (continuous_id.const_smul t))
  have hρ : Continuous ((boundaryMollifier m).normed volume) :=
    (boundaryMollifier m).continuous_normed
  have hs : HasCompactSupport (fun y ↦ (boundaryMollifier m).normed volume y * h (x - t • y)) := by
    exact ((boundaryMollifier m).hasCompactSupport_normed (μ := volume)).mul_right
  exact (hρ.mul hc).integrable_of_hasCompactSupport hs
theorem norm_regularizedTrace_le {m : ℕ} {α : ℝ}
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    |regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t x| ≤ ‖h‖ := by
  have hb : ∀ᵐ y, ‖(boundaryMollifier m).normed volume y *
      OAI.Analysis.Normed.Function.Holder.HolderMap.value h (x - t • y)‖ ≤ (boundaryMollifier m).normed volume y * ‖h‖ := by
    filter_upwards with y
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ((boundaryMollifier m).nonneg_normed y)]
    exact mul_le_mul_of_nonneg_left (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le h _)
      ((boundaryMollifier m).nonneg_normed y)
  have hi := ((boundaryMollifier m).integrable_normed (μ := volume)).mul_const ‖h‖
  simpa only [regularizedTrace, Real.norm_eq_abs, integral_mul_const,
    (boundaryMollifier m).integral_normed, one_mul] using norm_integral_le_of_norm_le hi hb
theorem regularizedTrace_sub {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : Continuous h)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    regularizedTrace h t x - h x =
      ∫ y, (boundaryMollifier m).normed volume y * (h (x - t • y) - h x) := by
  have hc : h x = ∫ y, (boundaryMollifier m).normed volume y * h x := by
    rw [integral_mul_const, (boundaryMollifier m).integral_normed, one_mul]
  change (∫ y, (boundaryMollifier m).normed volume y * h (x - t • y)) - h x = _
  conv_lhs => rw [hc]
  rw [← integral_sub (integrable_regularizedTrace h hh t x)
    (((boundaryMollifier m).integrable_normed (μ := volume)).mul_const (h x))]
  apply integral_congr_ae
  filter_upwards with y
  ring
theorem norm_regularizedTrace_sub_le {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    |regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t x - OAI.Analysis.Normed.Function.Holder.HolderMap.value h x| ≤ ‖h‖ * |t| ^ α := by
  rw [regularizedTrace_sub _ (OAI.Analysis.Normed.Function.Holder.HolderMap.value h).continuous]
  have hb : ∀ᵐ y, ‖(boundaryMollifier m).normed volume y *
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value h (x - t • y) - OAI.Analysis.Normed.Function.Holder.HolderMap.value h x)‖ ≤
      (boundaryMollifier m).normed volume y * (‖h‖ * |t| ^ α) := by
    filter_upwards with y
    by_cases hy : (boundaryMollifier m).normed volume y = 0
    · simp [hy]
    have hymem : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 := by
      change y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (boundaryMollifier m).rOut
      rw [← (boundaryMollifier m).support_normed_eq (μ := volume)]
      exact hy
    have hynorm : ‖y‖ ≤ 1 := (mem_ball_zero_iff.mp hymem).le
    have hd : ‖x - t • y - x‖ ≤ |t| := by
      have he : x - t • y - x = -(t • y) := by abel
      rw [he, norm_neg, norm_smul, Real.norm_eq_abs]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hynorm (abs_nonneg t)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ((boundaryMollifier m).nonneg_normed y)]
    apply mul_le_mul_of_nonneg_left _ ((boundaryMollifier m).nonneg_normed y)
    have hh := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le h (x - t • y) x
    rw [dist_eq_norm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hd hα) (norm_nonneg h))
  have hi := ((boundaryMollifier m).integrable_normed (μ := volume)).mul_const (‖h‖ * |t| ^ α)
  simpa only [Real.norm_eq_abs, integral_mul_const,
    (boundaryMollifier m).integral_normed, one_mul] using norm_integral_le_of_norm_le hi hb
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierKernel ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Schauder
public def boundarySmoothingKernel (m : ℕ)
    (q : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) : ℝ :=
  (|q.1.1| ^ m)⁻¹ * (boundaryMollifier m).normed volume (q.1.1⁻¹ • (q.1.2 - q.2))
theorem regularizedTrace_kernel {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    {t : ℝ} (ht : t ≠ 0) (z : EuclideanSpace ℝ (Fin m)) :
    regularizedTrace h t z = ∫ y, boundarySmoothingKernel m ((t, z), y) * h y := by
  let f := fun y : EuclideanSpace ℝ (Fin m) =>
    (boundaryMollifier m).normed volume (t⁻¹ • y) * h (z - y)
  have hi := Measure.integral_comp_smul volume f t
  have he : (fun y => f (t • y)) =
      (fun y => (boundaryMollifier m).normed volume y * h (z - t • y)) := by
    funext y
    simp only [f, inv_smul_smul₀ ht]
  rw [he] at hi
  change regularizedTrace h t z = _ at hi
  rw [finrank_euclideanSpace, Fintype.card_fin, abs_inv, abs_pow, smul_eq_mul] at hi
  rw [hi]
  have hs := integral_sub_left_eq_self f volume z
  rw [← hs, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [boundarySmoothingKernel, f, sub_sub_cancel]
  ring
theorem contDiffOn_boundarySmoothingKernel (m : ℕ) :
    ContDiffOn ℝ ∞ (boundarySmoothingKernel m) {q | q.1.1 ≠ 0} := by
  intro q hq
  have ht : ContDiffAt ℝ ∞ (fun p : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) => p.1.1) q :=
    contDiffAt_fst.fst
  have hz : ContDiffAt ℝ ∞ (fun p : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) => p.1.2 - p.2) q :=
    contDiffAt_fst.snd.sub contDiffAt_snd
  have harg := (ht.inv hq).smul hz
  have hρ : ContDiff ℝ ∞ ((boundaryMollifier m).normed volume) :=
    (boundaryMollifier m).contDiff_normed (μ := volume)
  exact (((ht.abs hq).pow m).inv (pow_ne_zero _ (abs_ne_zero.mpr hq))).mul
    (hρ.contDiffAt.comp q harg) |>.contDiffWithinAt
theorem boundarySmoothingKernel_eq_zero {m : ℕ} {t : ℝ} (ht : t ≠ 0)
    (z y : EuclideanSpace ℝ (Fin m)) (hy : |t| + ‖z‖ < ‖y‖) :
    boundarySmoothingKernel m ((t, z), y) = 0 := by
  suffices hzero : (boundaryMollifier m).normed volume (t⁻¹ • (z - y)) = 0 by
    simp only [boundarySmoothingKernel, hzero, mul_zero]
  by_contra hn
  have hm : t⁻¹ • (z - y) ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    change t⁻¹ • (z - y) ∈ ball (0 : EuclideanSpace ℝ (Fin m)) (boundaryMollifier m).rOut
    rw [← (boundaryMollifier m).support_normed_eq (μ := volume)]
    exact hn
  have hb : ‖z - y‖ < |t| := by
    have hh := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hm) (abs_pos.mpr ht)
    rw [← Real.norm_eq_abs t, ← norm_smul, smul_inv_smul₀ ht, mul_one] at hh
    simpa only [Real.norm_eq_abs] using hh
  have hn := norm_sub_le z (z - y)
  rw [sub_sub_cancel] at hn
  linarith
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierSmooth ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Schauder
public def smoothingParameterSet (m : ℕ) (R : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
  {p | p.1 ≠ 0 ∧ |p.1| + ‖p.2‖ < R}
theorem isOpen_smoothingParameterSet (m : ℕ) (R : ℝ) : IsOpen (smoothingParameterSet m R) :=
  (isOpen_ne.preimage continuous_fst).inter
    (isOpen_lt (continuous_fst.abs.add continuous_snd.norm) continuous_const)
theorem regularizedTrace_eq_ball_kernel {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    {R : ℝ} {p : ℝ × EuclideanSpace ℝ (Fin m)} (hp : p ∈ smoothingParameterSet m R) :
    regularizedTrace h p.1 p.2 =
      ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin m)) R, boundarySmoothingKernel m (p, y) * h y := by
  rw [regularizedTrace_kernel h hp.1]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hn : R < ‖y‖ := lt_of_not_ge (fun hn => hy (mem_closedBall_zero_iff.mpr hn))
  rw [boundarySmoothingKernel_eq_zero hp.1 p.2 y (hp.2.trans hn), zero_mul]
theorem contDiffOn_regularizedTrace_parameterSet {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : Continuous h) (R : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h p.1 p.2)
      (smoothingParameterSet m R) := by
  let K := closedBall (0 : EuclideanSpace ℝ (Fin m)) R
  have hK : IsCompact K := isCompact_closedBall _ _
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume)⟩
  let ν : Measure K := (volume.restrict K).comap Subtype.val
  have hΩ : IsOpen {q : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) | q.1.1 ≠ 0} :=
    isOpen_ne.preimage (continuous_fst.fst)
  have hs := contDiffOn_weighted_kernel_integral (μ := ν)
    (isOpen_smoothingParameterSet m R) hΩ (boundarySmoothingKernel m)
    (contDiffOn_boundarySmoothingKernel m) (fun t : K => (t : EuclideanSpace ℝ (Fin m)))
    continuous_subtype_val (fun t : K => h t) (hh.comp continuous_subtype_val)
    (fun p hp _ => hp.1)
  apply hs.congr
  intro p hp
  rw [regularizedTrace_eq_ball_kernel h hp]
  have he := integral_subtype_comap (μ := volume.restrict K) hK.isClosed.measurableSet
    (fun y => boundarySmoothingKernel m (p, y) * h y)
  simpa only [ν, Measure.restrict_restrict hK.isClosed.measurableSet, inter_self,
    smul_eq_mul, mul_comm] using he.symm
theorem contDiffAt_regularizedTrace {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : Continuous h)
    (p : ℝ × EuclideanSpace ℝ (Fin m)) (hp : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h q.1 q.2) p := by
  let R := |p.1| + ‖p.2‖ + 1
  have hmem : p ∈ smoothingParameterSet m R := ⟨hp, by dsimp [R]; linarith⟩
  exact (contDiffOn_regularizedTrace_parameterSet h hh R p hmem).contDiffAt
    ((isOpen_smoothingParameterSet m R).mem_nhds hmem)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierScaling ===
section
noncomputable section
open _root_.MeasureTheory Set
namespace OAI.Analysis.PDE.Schauder
theorem regularizedTrace_sub_const {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (hh : Continuous h) (c t : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    regularizedTrace (fun y => h y - c) t z = regularizedTrace h t z - c := by
  unfold regularizedTrace
  simp_rw [mul_sub]
  rw [integral_sub (integrable_regularizedTrace h hh t z)
    ((boundaryMollifier m).integrable_normed.mul_const c), integral_mul_const,
    (boundaryMollifier m).integral_normed, one_mul]
theorem regularizedTrace_affine_data {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (t s : ℝ) (z x : EuclideanSpace ℝ (Fin m)) :
    regularizedTrace (fun y => h (z + t • y)) s x =
      regularizedTrace h (t * s) (z + t • x) := by
  unfold regularizedTrace
  apply integral_congr_ae
  filter_upwards with y
  congr 2
  simp only [smul_sub, smul_smul]
  abel
theorem regularizedTrace_affine_cancel {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (hh : Continuous h) (t : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
      regularizedTrace (fun y => h (z + t • y) - h z) p.1 p.2) =
    (fun p => regularizedTrace h (t • p + (0, z)).1 (t • p + (0, z)).2 - h z) := by
  funext p
  have hc : Continuous (fun y : EuclideanSpace ℝ (Fin m) => h (z + t • y)) :=
    hh.comp (continuous_const.add (continuous_id.const_smul t))
  rw [regularizedTrace_sub_const (fun y => h (z + t • y)) hc, regularizedTrace_affine_data]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, add_zero,
    add_comm z]
theorem regularizedTrace_derivative_scaling {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (hh : Continuous h) {t : ℝ} (ht : t ≠ 0) (z : EuclideanSpace ℝ (Fin m))
    {n : ℕ} (hn : n ≠ 0) :
    ‖iteratedFDeriv ℝ n (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
      regularizedTrace (fun y => h (z + t • y) - h z) p.1 p.2) (1, 0)‖ =
    |t| ^ n * ‖iteratedFDeriv ℝ n (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
      regularizedTrace h p.1 p.2) (t, z)‖ := by
  rw [regularizedTrace_affine_cancel h hh t z, norm_iteratedFDeriv_sub_const _ _ _ hn]
  have hs := norm_iteratedFDeriv_affine_scalar
    (fun p : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h p.1 p.2) ht (0, z) (1, 0) n
  simpa only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, Prod.mk_add_mk, add_zero, zero_add] using hs
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.KernelJets ===
section
noncomputable section
open _root_.MeasureTheory Set Filter
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Green
variable {E A F : Type 0} {T : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace T] [CompactSpace T] [T2Space T] [SecondCountableTopology T]
  [MeasurableSpace T] [BorelSpace T] {μ : Measure T} [IsFiniteMeasure μ]
local instance kernelJetFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance kernelJetFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance kernelJetSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance kernelJetSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance kernelJetThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance kernelJetThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance kernelJetFirstComplete : CompleteSpace (E →L[ℝ] F) := ContinuousLinearMap.instCompleteSpace
local instance kernelJetSecondComplete : CompleteSpace (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.instCompleteSpace
local instance kernelJetThirdComplete : CompleteSpace (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.instCompleteSpace
omit [CompleteSpace F] in
theorem weighted_kernel_integral_three_derivatives {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (K : E × A → F)
    (hK : ContDiffOn ℝ ∞ K Ω) (s : T → A) (hs : Continuous s)
    (w : T → ℝ) (hw : Continuous w)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) {x : E} (hx : x ∈ U) :
    let I := fun y => ∫ t, w t • K (y, s t) ∂μ
    fderiv ℝ I x = (∫ t, w t • OAI.Analysis.PDE.Green.partialFirstDerivative K (x, s t) ∂μ) ∧
    fderiv ℝ (fderiv ℝ I) x =
      (∫ t, w t • OAI.Analysis.PDE.Green.partialFirstDerivative (OAI.Analysis.PDE.Green.partialFirstDerivative K) (x, s t) ∂μ) ∧
    fderiv ℝ (fderiv ℝ (fderiv ℝ I)) x =
      (∫ t, w t • OAI.Analysis.PDE.Green.partialFirstDerivative (OAI.Analysis.PDE.Green.partialFirstDerivative (OAI.Analysis.PDE.Green.partialFirstDerivative K)) (x, s t) ∂μ) := by
  dsimp only
  let K₁ := OAI.Analysis.PDE.Green.partialFirstDerivative K
  let K₂ := OAI.Analysis.PDE.Green.partialFirstDerivative K₁
  have hK₁ := OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK
  have hK₂ := OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK₁
  have h₁ (y : E) (hy : y ∈ U) :=
    (hasFDerivAt_weighted_kernel_integral hU hΩ K hK s hs w hw hdom hy (μ := μ)).fderiv
  have h₂ (y : E) (hy : y ∈ U) :
      fderiv ℝ (fderiv ℝ (fun z => ∫ t, w t • K (z, s t) ∂μ)) y =
        ∫ t, w t • K₂ (y, s t) ∂μ := by
    have he : (fderiv ℝ (fun z => ∫ t, w t • K (z, s t) ∂μ)) =ᶠ[𝓝 y]
        (fun z => ∫ t, w t • K₁ (z, s t) ∂μ) := by
      filter_upwards [hU.mem_nhds hy] with z hz using h₁ z hz
    rw [he.fderiv_eq]
    exact (hasFDerivAt_weighted_kernel_integral hU hΩ K₁ hK₁ s hs w hw hdom hy (μ := μ)).fderiv
  refine ⟨h₁ x hx, h₂ x hx, ?_⟩
  have he : (fderiv ℝ (fderiv ℝ (fun z => ∫ t, w t • K (z, s t) ∂μ))) =ᶠ[𝓝 x]
      (fun z => ∫ t, w t • K₂ (z, s t) ∂μ) := by
    filter_upwards [hU.mem_nhds hx] with z hz using h₂ z hz
  rw [he.fderiv_eq]
  exact (hasFDerivAt_weighted_kernel_integral hU hΩ K₂ hK₂ s hs w hw hdom hx (μ := μ)).fderiv
omit [CompleteSpace F] [TopologicalSpace T] [CompactSpace T] [T2Space T] [SecondCountableTopology T] [BorelSpace T] in
theorem norm_weighted_integral_le (f : T → F) (w : T → ℝ) {M W : ℝ}
    (hf : ∀ t, ‖f t‖ ≤ M) (hw : ∀ t, |w t| ≤ W) (hM : 0 ≤ M) :
    ‖∫ t, w t • f t ∂μ‖ ≤ μ.real univ * (W * M) := by
  have hb : ∀ᵐ t ∂μ, ‖w t • f t‖ ≤ W * M := by
    filter_upwards with t
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hf t) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hw t) hM)
  have hi := norm_integral_le_of_norm_le (integrable_const (W * M) (μ := μ)) hb
  simpa only [integral_const, smul_eq_mul] using hi
omit [CompleteSpace F] in
theorem exists_weighted_kernel_three_bound {U : Set E} (hU : IsOpen U)
    {Ω : Set (E × A)} (hΩ : IsOpen Ω) (K : E × A → F)
    (hK : ContDiffOn ℝ ∞ K Ω) (s : T → A) (hs : Continuous s)
    (hdom : ∀ x ∈ U, ∀ t, (x, s t) ∈ Ω) {x : E} (hx : x ∈ U) :
    ∃ C > 0, ∀ (w : T → ℝ), Continuous w → ∀ W, 0 ≤ W → (∀ t, |w t| ≤ W) →
      let I := fun y => ∫ t, w t • K (y, s t) ∂μ
      ‖fderiv ℝ I x‖ ≤ C * W ∧
      ‖fderiv ℝ (fderiv ℝ I) x‖ ≤ C * W ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ I)) x‖ ≤ C * W := by
  have hsect {G : Type 0} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (g : E × A → G) (hg : ContinuousOn g Ω) : Continuous (fun t => g (x, s t)) := by
    rw [← continuousOn_univ]
    exact hg.comp (continuous_const.prodMk hs).continuousOn (fun t _ => hdom x hx t)
  let K₁ := OAI.Analysis.PDE.Green.partialFirstDerivative K
  let K₂ := OAI.Analysis.PDE.Green.partialFirstDerivative K₁
  let K₃ := OAI.Analysis.PDE.Green.partialFirstDerivative K₂
  have hK₁ := OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK
  have hK₂ := OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK₁
  have hK₃ := OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative hΩ hK₂
  obtain ⟨M₁, hM₁⟩ := isCompact_univ.exists_bound_of_continuousOn (hsect K₁ hK₁.continuousOn).continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_univ.exists_bound_of_continuousOn (hsect K₂ hK₂.continuousOn).continuousOn
  obtain ⟨M₃, hM₃⟩ := isCompact_univ.exists_bound_of_continuousOn (hsect K₃ hK₃.continuousOn).continuousOn
  let M := |M₁| + |M₂| + |M₃| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hm₁ : ∀ t, ‖K₁ (x, s t)‖ ≤ M := by
    intro t
    have ht := hM₁ t (mem_univ t)
    dsimp [M]
    linarith [le_abs_self M₁, abs_nonneg M₂, abs_nonneg M₃]
  have hm₂ : ∀ t, ‖K₂ (x, s t)‖ ≤ M := by
    intro t
    have ht := hM₂ t (mem_univ t)
    dsimp [M]
    linarith [le_abs_self M₂, abs_nonneg M₁, abs_nonneg M₃]
  have hm₃ : ∀ t, ‖K₃ (x, s t)‖ ≤ M := by
    intro t
    have ht := hM₃ t (mem_univ t)
    dsimp [M]
    linarith [le_abs_self M₃, abs_nonneg M₁, abs_nonneg M₂]
  refine ⟨(μ.real univ + 1) * M, mul_pos (by positivity) hM, ?_⟩
  intro w hw W hW hsup
  dsimp only
  obtain ⟨h₁, h₂, h₃⟩ := weighted_kernel_integral_three_derivatives hU hΩ K hK s hs w hw hdom hx (μ := μ)
  rw [h₁, h₂, h₃]
  have hbound : μ.real univ * (W * M) ≤ (μ.real univ + 1) * M * W := by
    nlinarith [mul_nonneg hW hM.le]
  exact ⟨(norm_weighted_integral_le _ w hm₁ hsup hM.le).trans hbound,
    (norm_weighted_integral_le _ w hm₂ hsup hM.le).trans hbound,
    (norm_weighted_integral_le _ w hm₃ hsup hM.le).trans hbound⟩
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierUnit ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Schauder
local instance unitJetFirstGroup (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance unitJetFirstSpace (m : ℕ) : NormedSpace ℝ ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance unitJetSecondGroup (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance unitJetSecondSpace (m : ℕ) : NormedSpace ℝ ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance unitJetThirdGroup (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem exists_regularizedTrace_unit_three_bound (m : ℕ) :
    ∃ C > 0, ∀ (h : EuclideanSpace ℝ (Fin m) → ℝ), Continuous h →
      ∀ W, 0 ≤ W → (∀ y, ‖y‖ ≤ 3 → |h y| ≤ W) →
      let S := fun p : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h p.1 p.2
      ‖fderiv ℝ S (1, 0)‖ ≤ C * W ∧
      ‖fderiv ℝ (fderiv ℝ S) (1, 0)‖ ≤ C * W ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ S)) (1, 0)‖ ≤ C * W := by
  let K := closedBall (0 : EuclideanSpace ℝ (Fin m)) 3
  have hK : IsCompact K := isCompact_closedBall _ _
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume)⟩
  let ν : Measure K := (volume.restrict K).comap Subtype.val
  have hΩ : IsOpen {q : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) | q.1.1 ≠ 0} :=
    isOpen_ne.preimage continuous_fst.fst
  have hx : (1, (0 : EuclideanSpace ℝ (Fin m))) ∈ smoothingParameterSet m 3 := by
    constructor <;> norm_num
  obtain ⟨C, hC, hb⟩ := exists_weighted_kernel_three_bound (μ := ν)
    (isOpen_smoothingParameterSet m 3) hΩ (boundarySmoothingKernel m)
    (contDiffOn_boundarySmoothingKernel m) (fun t : K => (t : EuclideanSpace ℝ (Fin m)))
    continuous_subtype_val (fun p hp _ => hp.1) hx
  refine ⟨C, hC, ?_⟩
  intro h hh W hW hsup
  have hbounds := hb (fun t : K => h t) (hh.comp continuous_subtype_val) W hW
    (fun t => hsup t (mem_closedBall_zero_iff.mp t.property))
  have he : (fun p : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h p.1 p.2) =ᶠ[𝓝 (1, 0)]
      (fun p => ∫ t : K, h t • boundarySmoothingKernel m (p, t) ∂ν) := by
    filter_upwards [(isOpen_smoothingParameterSet m 3).mem_nhds hx] with p hp
    rw [regularizedTrace_eq_ball_kernel h hp]
    have hi := integral_subtype_comap (μ := volume.restrict K) hK.isClosed.measurableSet
      (fun y => boundarySmoothingKernel m (p, y) * h y)
    simpa only [ν, Measure.restrict_restrict hK.isClosed.measurableSet, inter_self,
      smul_eq_mul, mul_comm] using hi.symm
  dsimp only
  rw [he.fderiv_eq, he.fderiv.fderiv_eq, he.fderiv.fderiv.fderiv_eq]
  exact hbounds
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierEstimates ===
section
noncomputable section
open _root_.MeasureTheory Set
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
theorem exists_regularizedTrace_unit_iterated_bound (m : ℕ) :
    ∃ C > 0, ∀ (h : EuclideanSpace ℝ (Fin m) → ℝ), Continuous h →
      ∀ W, 0 ≤ W → (∀ y, ‖y‖ ≤ 3 → |h y| ≤ W) → ∀ n : ℕ, 1 ≤ n → n ≤ 3 →
      ‖iteratedFDeriv ℝ n (fun p : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace h p.1 p.2)
        (1, 0)‖ ≤ C * W := by
  obtain ⟨C, hC, hb⟩ := exists_regularizedTrace_unit_three_bound m
  refine ⟨C, hC, ?_⟩
  intro h hh W hW hsup n hn hn3
  obtain ⟨h₁, h₂, h₃⟩ := hb h hh W hW hsup
  interval_cases n
  · simpa only [norm_iteratedFDeriv_one] using h₁
  · rw [show 2 = 1 + 1 by rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    exact h₂
  · rw [show 3 = 2 + 1 by rfl, ← norm_iteratedFDeriv_fderiv,
      show 2 = 1 + 1 by rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    exact h₃
theorem exists_regularizedTrace_holder_derivative_bound (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α,
      ∀ (p : ℝ × EuclideanSpace ℝ (Fin m)), p.1 ≠ 0 → ∀ n : ℕ, 1 ≤ n → n ≤ 3 →
      ‖iteratedFDeriv ℝ n (fun q : ℝ × EuclideanSpace ℝ (Fin m) =>
        regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) q.1 q.2) p‖ ≤
        C * ‖h‖ * |p.1| ^ (α - (n : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := exists_regularizedTrace_unit_iterated_bound m
  refine ⟨C * (3 : ℝ) ^ α, mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro h p hp n hn hn3
  let g := fun y : EuclideanSpace ℝ (Fin m) => OAI.Analysis.Normed.Function.Holder.HolderMap.value h (p.2 + p.1 • y) - OAI.Analysis.Normed.Function.Holder.HolderMap.value h p.2
  have hg : Continuous g := ((OAI.Analysis.Normed.Function.Holder.HolderMap.value h).continuous.comp
    (continuous_const.add (continuous_id.const_smul p.1))).sub continuous_const
  have hsup : ∀ y, ‖y‖ ≤ 3 → |g y| ≤ ‖h‖ * |p.1| ^ α * (3 : ℝ) ^ α := by
    intro y hy
    have ht := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le h (p.2 + p.1 • y) p.2
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at ht
    have hh := Real.rpow_le_rpow (mul_nonneg (abs_nonneg p.1) (norm_nonneg y))
      (mul_le_mul_of_nonneg_left hy (abs_nonneg p.1)) hα
    calc
      |g y| ≤ ‖h‖ * (|p.1| * ‖y‖) ^ α := by simpa only [g, Real.norm_eq_abs] using ht
      _ ≤ ‖h‖ * (|p.1| * 3) ^ α := mul_le_mul_of_nonneg_left hh (norm_nonneg _)
      _ = ‖h‖ * |p.1| ^ α * (3 : ℝ) ^ α := by rw [Real.mul_rpow (abs_nonneg _) (by norm_num)]; ring
  have hunit := hb g hg (‖h‖ * |p.1| ^ α * (3 : ℝ) ^ α) (by positivity) hsup n hn hn3
  rw [show g = (fun y => OAI.Analysis.Normed.Function.Holder.HolderMap.value h (p.2 + p.1 • y) - OAI.Analysis.Normed.Function.Holder.HolderMap.value h p.2) by rfl,
    regularizedTrace_derivative_scaling _ (OAI.Analysis.Normed.Function.Holder.HolderMap.value h).continuous hp p.2 (by omega)] at hunit
  have htp : 0 < |p.1| := abs_pos.mpr hp
  have hpow : |p.1| ^ (α - (n : ℝ)) * |p.1| ^ n = |p.1| ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_add htp]
    congr 1
    ring
  apply (mul_le_mul_iff_right₀ (pow_pos htp n)).mp
  calc
    _ ≤ C * (‖h‖ * |p.1| ^ α * (3 : ℝ) ^ α) := hunit
    _ = |p.1| ^ n * (C * (3 : ℝ) ^ α * ‖h‖ * |p.1| ^ (α - (n : ℝ))) := by
      rw [← hpow]
      ring
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.MollifierThree ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
local instance smoothingFirstGroup (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance smoothingFirstSpace (m : ℕ) : NormedSpace ℝ ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance smoothingSecondGroup (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance smoothingSecondSpace (m : ℕ) : NormedSpace ℝ ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance smoothingThirdGroup (m : ℕ) : NormedAddCommGroup ((ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem exists_regularizedTrace_three_derivative_bound (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α,
      ∀ (p : ℝ × EuclideanSpace ℝ (Fin m)), p.1 ≠ 0 →
      let S := fun q : ℝ × EuclideanSpace ℝ (Fin m) => regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) q.1 q.2
      ‖fderiv ℝ S p‖ ≤ C * ‖h‖ * |p.1| ^ (α - 1) ∧
      ‖fderiv ℝ (fderiv ℝ S) p‖ ≤ C * ‖h‖ * |p.1| ^ (α - 2) ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ S)) p‖ ≤ C * ‖h‖ * |p.1| ^ (α - 3) := by
  obtain ⟨C, hC, hb⟩ := exists_regularizedTrace_holder_derivative_bound m hα
  refine ⟨C, hC, ?_⟩
  intro h p hp
  dsimp only
  have h₁ := hb h p hp 1 (by omega) (by omega)
  have h₂ := hb h p hp 2 (by omega) (by omega)
  have h₃ := hb h p hp 3 (by omega) (by omega)
  simp only [norm_iteratedFDeriv_one, Nat.cast_one] at h₁
  rw [show 2 = 1 + 1 by rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h₂
  rw [show 3 = 2 + 1 by rfl, ← norm_iteratedFDeriv_fderiv,
    show 2 = 1 + 1 by rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h₃
  exact ⟨h₁, by norm_num only [Nat.cast_add, Nat.cast_one] at h₂; exact h₂,
    by norm_num only [Nat.cast_add, Nat.cast_one] at h₃; exact h₃⟩
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftData ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local instance dataFirstGroup : NormedAddCommGroup ((ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] ℝ) := inferInstance
local instance dataFirstSpace : NormedSpace ℝ ((ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] ℝ) := inferInstance
local instance dataSecondGroup : NormedAddCommGroup ((ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] (ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] ℝ) := inferInstance
local instance dataSecondSpace : NormedSpace ℝ ((ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] (ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] ℝ) := inferInstance
local instance dataThirdGroup : NormedAddCommGroup ((ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] (ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] (ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] ℝ) := inferInstance
local instance dataThirdSpace : NormedSpace ℝ ((ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] (ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] (ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] ℝ) := inferInstance
theorem regularizedTrace_three_derivatives (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (p : (ℝ × (EuclideanSpace ℝ (Fin m)))) (hp : p.1 ≠ 0) :
    let S := fun q : (ℝ × (EuclideanSpace ℝ (Fin m))) ↦ regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) q.1 q.2
    HasFDerivAt S (fderiv ℝ S p) p ∧
      HasFDerivAt (fderiv ℝ S) (fderiv ℝ (fderiv ℝ S) p) p ∧
      HasFDerivAt (fderiv ℝ (fderiv ℝ S)) (fderiv ℝ (fderiv ℝ (fderiv ℝ S)) p) p := by
  dsimp only
  have hs := contDiffAt_regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) (OAI.Analysis.Normed.Function.Holder.HolderMap.value h).continuous p hp
  have hs1 := hs.fderiv_right (m := 2) (WithTop.coe_le_coe.mpr le_top)
  have hs2 := hs1.fderiv_right (m := 1) (by norm_num)
  exact ⟨(hs.differentiableAt (by simp)).hasFDerivAt,
    (hs1.differentiableAt (by norm_num)).hasFDerivAt,
    (hs2.differentiableAt (by norm_num)).hasFDerivAt⟩
theorem exists_boundaryLiftRegularization (hα : 0 ≤ α) (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1)
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    ∃ a : BoundaryLiftRegularization (innerSL ℝ e) α,
      a.s = (fun x ↦ regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) (inner ℝ e x) (normalProjection e x)) ∧
      a.b = (fun x ↦ OAI.Analysis.Normed.Function.Holder.HolderMap.value h (normalProjection e x)) := by
  obtain ⟨C, hC, hb⟩ := exists_regularizedTrace_three_derivative_bound m hα
  let L := normalRegularizationMap e
  let S := fun q : (ℝ × (EuclideanSpace ℝ (Fin m))) ↦ regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) q.1 q.2
  let D := fun x ↦ precomposeJet L (fderiv ℝ S (L x))
  let DD := fun x ↦ precomposeSecondJet L (fderiv ℝ (fderiv ℝ S) (L x))
  let DDD := fun x ↦ precomposeThirdJet L (fderiv ℝ (fderiv ℝ (fderiv ℝ S)) (L x))
  have hL : ‖L‖ ≤ 1 := norm_normalRegularizationMap_le e he
  have hder (x : (EuclideanSpace ℝ (Fin m))) (hx : (innerSL ℝ e) x ≠ 0) :=
    regularizedTrace_three_derivatives h (L x) hx
  refine ⟨{
    s := fun x ↦ S (L x)
    b := fun x ↦ OAI.Analysis.Normed.Function.Holder.HolderMap.value h (normalProjection e x)
    D := D
    DD := DD
    DDD := DDD
    M := ‖h‖
    H := ‖h‖
    C0 := ‖h‖
    C1 := C * ‖h‖
    C2 := C * ‖h‖
    C3 := C * ‖h‖
    nonneg_M := norm_nonneg h
    nonneg_H := norm_nonneg h
    nonneg_C0 := norm_nonneg h
    nonneg_C1 := mul_nonneg hC.le (norm_nonneg h)
    nonneg_C2 := mul_nonneg hC.le (norm_nonneg h)
    nonneg_C3 := mul_nonneg hC.le (norm_nonneg h)
    bounded := fun x ↦ norm_regularizedTrace_le h _ _
    holder := ?_
    error := fun x ↦ norm_regularizedTrace_sub_le hα h _ _
    deriv_s := ?_
    deriv_D := ?_
    deriv_DD := ?_
    bound_D := ?_
    bound_DD := ?_
    bound_DDD := ?_
  }, rfl, rfl⟩
  · intro x y
    have hp : ‖normalProjection e x - normalProjection e y‖ ≤ ‖x - y‖ := by
      change ‖normalProjectionMap e x - normalProjectionMap e y‖ ≤ _
      rw [← map_sub]
      exact norm_normalProjection_le e he (x - y)
    have hhb := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le h (normalProjection e x) (normalProjection e y)
    simp only [Real.norm_eq_abs, dist_eq_norm] at hhb
    exact hhb.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hp hα) (norm_nonneg h))
  · intro x hx
    exact (hder x hx).1.comp x L.hasFDerivAt
  · intro x hx
    exact hasFDerivAt_precomposeFirstJet L (fderiv ℝ S) (fderiv ℝ (fderiv ℝ S)) x
      (hder x hx).2.1
  · intro x hx
    exact hasFDerivAt_precomposeSecondJet L (fderiv ℝ (fderiv ℝ S))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ S))) x (hder x hx).2.2
  · intro x hx
    exact (norm_precomposeJet_apply L hL _).trans (hb h (L x) hx).1
  · intro x hx
    exact (norm_precomposeSecondJet_apply L hL _).trans (hb h (L x) hx).2.1
  · intro x hx
    exact (norm_precomposeThirdJet L hL _).trans (hb h (L x) hx).2.2
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftFirst ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
public def regularizedBoundaryLift {m : ℕ} (e : EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (inner ℝ e x) ^ 2 / 2 * regularizedTrace h (inner ℝ e x) (normalProjection e x)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftRaw ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local instance rawFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance rawFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance rawSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance rawSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem boundaryLiftRegularization_value_eq (e : (EuclideanSpace ℝ (Fin m))) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (a : BoundaryLiftRegularization (innerSL ℝ e) α)
    (ha : a.s = fun x ↦ regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) (inner ℝ e x) (normalProjection e x)) :
    a.value = regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) := by
  ext x
  simp only [OAI.Analysis.PDE.Schauder.BoundaryLiftRegularization.value, regularizedBoundaryLift, ha]
  rfl
theorem contDiff_regularizedBoundaryLift (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    ContDiff ℝ 2 (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h)) := by
  obtain ⟨a, ha, _⟩ := exists_boundaryLiftRegularization hα.le e he h
  have hℓ : ‖innerSL ℝ e‖ ≤ 1 := by rw [innerSL_apply_norm, he]
  rw [← boundaryLiftRegularization_value_eq e h a ha]
  exact a.contDiff_value hℓ hα hαone
theorem exists_regularizedBoundaryLift_hessian_holder (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    ∃ C ≥ 0, ∀ x y,
      ‖fderiv ℝ (fderiv ℝ (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h))) x -
        fderiv ℝ (fderiv ℝ (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h))) y‖ ≤
        C * ‖x - y‖ ^ α := by
  obtain ⟨a, ha, _⟩ := exists_boundaryLiftRegularization hα.le e he h
  have hℓ : ‖innerSL ℝ e‖ ≤ 1 := by rw [innerSL_apply_norm, he]
  have hn : 0 ≤ a.holderConstant := by
    dsimp only [OAI.Analysis.PDE.Schauder.BoundaryLiftRegularization.holderConstant]
    have h0 := a.nonneg_C0
    have h1 := a.nonneg_C1
    have h2 := a.nonneg_C2
    have h3 := a.nonneg_C3
    have hH := a.nonneg_H
    positivity
  refine ⟨a.holderConstant, hn, ?_⟩
  rw [← boundaryLiftRegularization_value_eq e h a ha, a.fderiv_fderiv_value hℓ hα]
  exact a.second_holder hℓ hα hαone
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftCompact ===
section
noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local instance compactLiftFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance compactLiftFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance compactLiftSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance compactLiftSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
public def compactBoundaryLift (e : (EuclideanSpace ℝ (Fin m))) (R : ℝ) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (x : (EuclideanSpace ℝ (Fin m))) : ℝ :=
  radialCutoff R x * regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) x
theorem contDiff_compactBoundaryLift (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (R : ℝ) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    ContDiff ℝ 2 (compactBoundaryLift e R h) :=
  ((contDiff_radialCutoff R).of_le (WithTop.coe_le_coe.mpr le_top)).mul
    (contDiff_regularizedBoundaryLift hα hαone e he h)
theorem hasCompactSupport_compactBoundaryLift (e : (EuclideanSpace ℝ (Fin m))) {R : ℝ} (hR : 0 < R)
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) : HasCompactSupport (compactBoundaryLift e R h) :=
  (hasCompactSupport_radialCutoff hR).mul_right
theorem exists_compactBoundaryLift_hessian_holder (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) {R : ℝ} (hR : 0 < R) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α,
      ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ (compactBoundaryLift e R h)) x := by
  obtain ⟨C, hC, hh⟩ := exists_regularizedBoundaryLift_hessian_holder hα hαone e he h
  exact OAI.Analysis.PDE.Nonlinear.exists_cutoff_hessian_holder (radialCutoff R)
    (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h))
    ((contDiff_radialCutoff R).of_le (WithTop.coe_le_coe.mpr le_top)) (hasCompactSupport_radialCutoff hR)
    (contDiff_regularizedBoundaryLift hα hαone e he h) 0
    (r := 2 * R) (R := 2 * R + 1) (by linarith) (by linarith) hα.le hαone.le hC
    (fun x ↦ ⟨radialCutoff_nonneg R x, radialCutoff_le_one R x⟩)
    (by
      intro x hx
      apply radialCutoff_zero hR
      have := not_le.mp (show ¬ ‖x‖ ≤ 2 * R by simpa only [mem_closedBall, dist_zero_right] using hx)
      linarith)
    (fun x _ y _ ↦ hh x y)
theorem exists_globalC2Holder_compactBoundaryLift (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) {R : ℝ} (hR : 0 < R) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    ∃ W : GlobalC2Holder m α,
      ∀ x : (EuclideanSpace ℝ (Fin m)), OAI.Analysis.Normed.Function.Holder.C2Holder.value W ⟨x, mem_univ x⟩ = compactBoundaryLift e R h x := by
  let f := compactBoundaryLift e R h
  have hf : ContDiff ℝ 2 f := contDiff_compactBoundaryLift hα hαone e he R h
  have hfc : HasCompactSupport f := hasCompactSupport_compactBoundaryLift e hR h
  obtain ⟨H, hH⟩ := exists_compactBoundaryLift_hessian_holder hα hαone e he hR h
  obtain ⟨M0, h0⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨M1, h1⟩ := (hfc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hf.fderiv_right (m := 1) (by norm_num)).continuous
  have h2 (x : (EuclideanSpace ℝ (Fin m))) : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ‖H‖ := by
    rw [← hH x]
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le H x
  have hh (x y : (EuclideanSpace ℝ (Fin m))) : ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤
      ‖H‖ * dist x y ^ α := by
    rw [← hH x, ← hH y]
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le H x y
  exact ⟨OAI.Analysis.Normed.Function.Holder.C2Holder.ofContDiff isOpen_univ (Subset.rfl : (univ : Set (EuclideanSpace ℝ (Fin m))) ⊆ univ) hα.le f hf
    (fun x _ ↦ h0 x) (fun x _ ↦ h1 x) (fun x _ ↦ h2 x) (fun x _ y _ ↦ hh x y),
    fun _ ↦ rfl⟩
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftEvaluation ===
section
noncomputable section
open _root_.MeasureTheory Set
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
theorem regularizedTrace_holder_add (h g : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (t : ℝ) (z : (EuclideanSpace ℝ (Fin m))) :
    regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value (h + g)) t z =
      regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t z + regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value g) t z := by
  change (∫ y, (boundaryMollifier m).normed volume y *
    (OAI.Analysis.Normed.Function.Holder.HolderMap.value h (z - t • y) + OAI.Analysis.Normed.Function.Holder.HolderMap.value g (z - t • y))) = _
  simp only [mul_add]
  exact integral_add (integrable_regularizedTrace _ (OAI.Analysis.Normed.Function.Holder.HolderMap.value h).continuous t z)
    (integrable_regularizedTrace _ (OAI.Analysis.Normed.Function.Holder.HolderMap.value g).continuous t z)
theorem regularizedTrace_holder_smul (c : ℝ) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (t : ℝ) (z : (EuclideanSpace ℝ (Fin m))) :
    regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value (c • h)) t z =
      c * regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t z := by
  change (∫ y, (boundaryMollifier m).normed volume y *
    (c * OAI.Analysis.Normed.Function.Holder.HolderMap.value h (z - t • y))) = _
  simp only [mul_left_comm _ c]
  exact integral_const_mul c _
public def regularizedTraceEvaluation (t : ℝ) (z : (EuclideanSpace ℝ (Fin m))) : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α →L[ℝ] ℝ :=
  LinearMap.mkContinuous {
    toFun := fun h ↦ regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t z
    map_add' := fun h g ↦ regularizedTrace_holder_add h g t z
    map_smul' := fun c h ↦ regularizedTrace_holder_smul c h t z
  } 1 (fun h ↦ by
    change ‖regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t z‖ ≤ 1 * ‖h‖
    simpa only [one_mul, Real.norm_eq_abs] using norm_regularizedTrace_le h t z)
@[simp] theorem regularizedTraceEvaluation_apply (t : ℝ) (z : (EuclideanSpace ℝ (Fin m))) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    regularizedTraceEvaluation t z h = regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t z := rfl
public def compactBoundaryLiftEvaluation (e : (EuclideanSpace ℝ (Fin m))) (R : ℝ) (x : (EuclideanSpace ℝ (Fin m))) : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α →L[ℝ] ℝ :=
  (radialCutoff R x * (inner ℝ e x) ^ 2 / 2) •
    regularizedTraceEvaluation (inner ℝ e x) (normalProjection e x)
@[simp] theorem compactBoundaryLiftEvaluation_apply (e : (EuclideanSpace ℝ (Fin m))) (R : ℝ) (x : (EuclideanSpace ℝ (Fin m)))
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    compactBoundaryLiftEvaluation e R x h = compactBoundaryLift e R h x := by
  simp only [compactBoundaryLiftEvaluation, smul_apply, smul_eq_mul,
    regularizedTraceEvaluation_apply, compactBoundaryLift, regularizedBoundaryLift]
  ring
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftBounded ===
section
noncomputable section
open Set Filter
open scoped Topology BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α R : ℝ}
local instance boundedLiftOpen : Fact (IsOpen (univ : Set (EuclideanSpace ℝ (Fin m)))) := ⟨isOpen_univ⟩
public def globalC2Evaluation (x : (EuclideanSpace ℝ (Fin m))) : GlobalC2Holder m α →L[ℝ] ℝ :=
  LinearMap.mkContinuous {
    toFun := fun W ↦ OAI.Analysis.Normed.Function.Holder.fullValue W x
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
  } 1 (fun W ↦ by
    change ‖OAI.Analysis.Normed.Function.Holder.fullValue W x‖ ≤ 1 * ‖W‖
    simpa only [one_mul] using OAI.Analysis.Normed.Function.Holder.fullValue_norm_le W x)
@[simp] theorem globalC2Evaluation_apply (x : (EuclideanSpace ℝ (Fin m))) (W : GlobalC2Holder m α) :
    globalC2Evaluation x W = OAI.Analysis.Normed.Function.Holder.fullValue W x := rfl
theorem globalC2_ext {W V : GlobalC2Holder m α}
    (h : ∀ x, OAI.Analysis.Normed.Function.Holder.fullValue W x = OAI.Analysis.Normed.Function.Holder.fullValue V x) : W = V := by
  apply OAI.Analysis.Normed.Function.Holder.C2Holder.value_injective (by simp)
  apply BoundedContinuousFunction.ext
  intro x
  exact h x
public def boundaryLift (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (hR : 0 < R) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) : GlobalC2Holder m α :=
  (exists_globalC2Holder_compactBoundaryLift hα hαone e he hR h).choose
theorem boundaryLift_value (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (hR : 0 < R) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (x : (EuclideanSpace ℝ (Fin m))) :
    OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLift hα hαone e he hR h) x = compactBoundaryLift e R h x :=
  (exists_globalC2Holder_compactBoundaryLift hα hαone e he hR h).choose_spec x
public def boundaryLiftLinear (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (hR : 0 < R) : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α →ₗ[ℝ] GlobalC2Holder m α where
  toFun := boundaryLift hα hαone e he hR
  map_add' := by
    intro h g
    apply globalC2_ext
    intro x
    change OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLift hα hαone e he hR (h + g)) x =
      OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLift hα hαone e he hR h) x + OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLift hα hαone e he hR g) x
    simp only [boundaryLift_value, ← compactBoundaryLiftEvaluation_apply, map_add]
  map_smul' := by
    intro c h
    apply globalC2_ext
    intro x
    change OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLift hα hαone e he hR (c • h)) x =
      c • OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLift hα hαone e he hR h) x
    simp only [boundaryLift_value, ← compactBoundaryLiftEvaluation_apply, map_smul]
theorem continuous_boundaryLiftLinear (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (hR : 0 < R) :
    Continuous (boundaryLiftLinear hα hαone e he hR) := by
  apply LinearMap.continuous_of_seq_closed_graph
  intro u h W hu hW
  apply globalC2_ext
  intro x
  have ha := ((globalC2Evaluation (α := α) x).continuous.tendsto W).comp hW
  have hb := ((compactBoundaryLiftEvaluation (α := α) e R x).continuous.tendsto h).comp hu
  have heq : (fun n ↦ globalC2Evaluation x (boundaryLiftLinear hα hαone e he hR (u n))) =
      (fun n ↦ compactBoundaryLiftEvaluation e R x (u n)) := by
    funext n
    simp only [globalC2Evaluation_apply, compactBoundaryLiftEvaluation_apply]
    exact boundaryLift_value hα hαone e he hR (u n) x
  change Tendsto (fun n ↦ globalC2Evaluation x (boundaryLiftLinear hα hαone e he hR (u n)))
    atTop (𝓝 (globalC2Evaluation x W)) at ha
  rw [heq] at ha
  have hv := tendsto_nhds_unique ha hb
  simp only [globalC2Evaluation_apply, compactBoundaryLiftEvaluation_apply] at hv
  exact hv.trans (boundaryLift_value hα hαone e he hR h x).symm
public def boundaryLiftCLM (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (hR : 0 < R) : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α →L[ℝ] GlobalC2Holder m α :=
  ⟨boundaryLiftLinear hα hαone e he hR, continuous_boundaryLiftLinear hα hαone e he hR⟩
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.LiftJets ===
section
noncomputable section
open Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local instance jetsFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance jetsFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance jetsSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance jetsSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.Jet.Lift ===
section
noncomputable section
open Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α R : ℝ}
local instance liftFinalFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance liftFinalFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance liftFinalSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance liftFinalSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.EvenExtension ===
section
noncomputable section
open Set InnerProductSpace
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def normalFold (e x : E) : E := if 0 ≤ inner ℝ e x then x else normalReflection e x
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.EvenHolder ===
section
noncomputable section
open Set Metric InnerProductSpace
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.SchauderLift ===
section
noncomputable section
open Set Metric InnerProductSpace Laplacian
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.Poisson ===
section
noncomputable section
open Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.CutoffSchauder ===
section
noncomputable section
open Set Metric Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.HolderExtension ===
section
noncomputable section
open Set InnerProductSpace
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {E F : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.HalfspaceJetExtension ===
section
open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local instance jetExtensionFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance jetExtensionFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.CutoffInterpolation ===
section
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local instance cutoffInterpFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance cutoffInterpFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance cutoffInterpMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance cutoffInterpMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.LocalCutoffSchauder ===
section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local instance localCutoffMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance localCutoffMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.Nested ===
section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local instance interiorNestedCutoffMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance interiorNestedCutoffMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.Unnormalize ===
section
noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.AffineDrift ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ}
public def affineDriftHolder (hα : 0 ≤ α) (b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α)
    (x₀ : E) (T : E ≃L[ℝ] E) (c : ℝ) : OAI.Analysis.Normed.Function.Holder.HolderMap E E α :=
  c • OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM T.symm.toContinuousLinearMap
    (holderLinearAffinePullback hα b x₀ T.toContinuousLinearMap)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.AffineBounds ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.LocalJet ===
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.InteriorPointwise ===
section
open Set Metric InnerProductSpace
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
variable {m : ℕ}
local instance interiorPointwiseFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance interiorPointwiseFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance interiorPointwiseSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance interiorPointwiseSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Moore.Divergence ===
section
open Set InnerProductSpace _root_.MeasureTheory
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green OAI.Analysis.PDE.Elliptic
public def mooreRealMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
  OAI.Analysis.Calculus.Quaternion.realCoefficients OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.LinearAlgebra.Moore.mooreCofactor n A)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Moore.Matrix ===
section
open Set Filter InnerProductSpace
open scoped Topology Matrix Matrix.Norms.Elementwise MatrixOrder ComplexOrder ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.MatrixTransport ===
section
open Set Metric
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
variable {I J : Type 0} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local instance matrixTransportINormedGroup : NormedAddCommGroup (Matrix I I ℝ) :=
  inferInstanceAs (NormedAddCommGroup (I → I → ℝ))
local instance matrixTransportINormedSpace : NormedSpace ℝ (Matrix I I ℝ) :=
  inferInstanceAs (NormedSpace ℝ (I → I → ℝ))
local instance matrixTransportJNormedGroup : NormedAddCommGroup (Matrix J J ℝ) :=
  inferInstanceAs (NormedAddCommGroup (J → J → ℝ))
local instance matrixTransportJNormedSpace : NormedSpace ℝ (Matrix J J ℝ) :=
  inferInstanceAs (NormedSpace ℝ (J → J → ℝ))
local instance matrixTransportMapNormedGroup :
    NormedAddCommGroup (Matrix J J ℝ →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (NormedAddCommGroup ((J → J → ℝ) →L[ℝ] (I → I → ℝ)))
public def matrixReindexLinear (e : I ≃ J) : Matrix J J ℝ →ₗ[ℝ] Matrix I I ℝ where
  toFun A i j := A (e i) (e j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
omit [DecidableEq I] [DecidableEq J] in
theorem norm_matrixReindex_le (e : I ≃ J) (A : Matrix J J ℝ) :
    ‖matrixReindexLinear e A‖ ≤ ‖A‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg A)).mpr
  intro i j
  exact Matrix.norm_entry_le_entrywise_sup_norm A
public def matrixReindexCLM (e : I ≃ J) : Matrix J J ℝ →L[ℝ] Matrix I I ℝ :=
  (matrixReindexLinear e).mkContinuous 1 (fun A ↦ by simpa using norm_matrixReindex_le e A)
public def coefficientReindex {α : ℝ} (hα : 0 ≤ α) (e : I ≃ J)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ J) (Matrix J J ℝ) α) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ I) (Matrix I I ℝ) α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.map (matrixReindexCLM e)
    (OAI.Analysis.PDE.Schauder.holderIsometricPullback hα (coordinateReindex e) (coordinateReindex e).isometry A)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.JetExtension ===
section
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
local instance extensionFirstGroup (E : Type 0) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance extensionFirstSpace (E : Type 0) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance extensionSecondGroup (E : Type 0) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance extensionSecondSpace (E : Type 0) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.EllipticLocal ===
section
noncomputable section
open Set Metric Matrix
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Interior ===
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.SmoothHolder ===
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.IndexedSchauder ===
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet
end OAI.Analysis.PDE.Nonlinear
end
end


end

section
open scoped BigOperators BoundedContinuousFunction Classical ComplexOrder Convolution ENNReal FourierTransform InnerProductSpace Matrix Matrix.Norms.Elementwise MatrixOrder Pointwise RealInnerProductSpace Topology
variable [_ca : RestrCutA] [_cb : RestrCutB] [_cc : RestrCutC]
noncomputable local instance (priority := high) _restr_uac_ms_d : MeasureTheory.MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance _restr_t1_g_d {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
noncomputable local instance _restr_t1_s_d {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
noncomputable local instance _restr_t2_g_d {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
noncomputable local instance _restr_t2_s_d {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
noncomputable local instance _restr_t3_g_d {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
noncomputable local instance _restr_t3_s_d {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
noncomputable local instance _restr_t4_g_d {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
noncomputable local instance _restr_t4_s_d {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance (priority := high) _restr_cs_fin_d {n s : ℕ} : Module.Finite ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) := by dsimp [OAI.Analysis.PDE.Dirichlet.CoordinateSpace]; infer_instance
noncomputable local instance _restr_mat_g_d {m : ℕ} : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) := inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
noncomputable local instance _restr_mat_s_d {m : ℕ} : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) := inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
public abbrev _RestrCutD_t0 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] (e : LinearIsometryEquiv (RingHom.id Real) E F) (A : ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E Real)) (B : ContinuousLinearMap (RingHom.id Real) F (ContinuousLinearMap (RingHom.id Real) F Real)), (∀ (v w : E), Eq (DFunLike.coe (DFunLike.coe A v) w) (DFunLike.coe (DFunLike.coe B (DFunLike.coe e v)) (DFunLike.coe e w))) → LE.le (Norm.norm A) (Norm.norm B)
public abbrev _RestrCutD_t1 : Prop := ∀ {n : ℕ} {P V ι : Type 0} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] (hn : 1 ≤ n) {e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Module.Basis ι ℝ P} {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {β t : ℝ} {s : ℕ → OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁} (L : OAI.Analysis.PDE.Dirichlet.BanachPathLimit e lat r B₀ F₀ F₁ hΩD β s t) (hr : ContDiff ℝ 3 r) (hB₀ : ContDiff ℝ 3 B₀) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) {α C M₀ M₁ M₂ M₃ : ℝ} (hα : 0 < α) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (h₀ : ∀ j x, r x ≤ 0 → ‖B₀ x+(s j).u x‖ ≤ M₀) (h₁ : ∀ j x, r x ≤ 0 → ‖fderiv ℝ (fun y => B₀ y+(s j).u y) x‖ ≤ M₁) (h₂ : ∀ j x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y)) x‖ ≤ M₂) (h₃ : ∀ j x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y))) x‖ ≤ M₃) (hholder : ∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+(s j).u z))) x - fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+(s j).u z))) y‖ ≤ C*dist x y^α), ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α, ‖T‖ ≤ max M₃ C ∧ ∀ x (hx : r x < 0), OAI.Analysis.Normed.Function.Holder.HolderMap.value T ⟨x, hx.le⟩ = fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)))) x
public abbrev _RestrCutD_t2 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι], LE.le (1 : Nat) n → ∀ (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)) (b : Module.Basis ι Real P) {C : Set V}, IsCompact C → ∀ {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiff Real (WithTop.some Top.top) r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Membership.mem C (Prod.snd (DFunLike.coe e x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) Real)) → ContDiff Real (4 : WithTop ENat) B₀ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b B₀ → ∀ {hΩD : LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))} {β : Real} {s : Nat → OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e b r B₀ F₀ F₁} {t : Real} (L : OAI.Analysis.PDE.Dirichlet.BanachPathLimit e b r B₀ F₀ F₁ hΩD β s t), Membership.mem (Set.Icc (0 : Real) (1 : Real)) t → ContDiffOn Real (4 : WithTop ENat) (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value (OAI.Analysis.PDE.Dirichlet.BanachPathLimit.value L))) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real)) → Exists fun (S : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e b r B₀ F₀ F₁) => And (Eq (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.t S) t) (∀ (x : Set.Elem (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))), Eq (HAdd.hAdd (B₀ (Subtype.val x)) (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.u S (Subtype.val x))) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.value (OAI.Analysis.PDE.Dirichlet.BanachPathLimit.value L)) x))
public abbrev _RestrCutD_t3 : Prop := ∀ {E F : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {r : E → ℝ} (hr : ContDiff ℝ 3 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ} (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩD α) (hv : ContDiffOn ℝ 3 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) {x | r x < 0}) (T : {x | r x ≤ 0} →ᵇ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F)) (hT : ∀ x (hx : r x < 0), T ⟨x, hx.le⟩ = fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)))) x), ContDiffOn ℝ 3 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) {x | r x ≤ 0}
public abbrev _RestrCutD_t4 : Prop := ∀ {m : Nat} {v : EuclideanSpace Real (Fin m) → Real}, ContDiff Real (2 : WithTop ENat) v → ∀ {S T : Set (EuclideanSpace Real (Fin m))} {α N P : Real}, LE.le (0 : Real) N → LE.le (0 : Real) P → LE.le (0 : Real) α → OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn v S α N → ∀ (A : ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) (EuclideanSpace Real (Fin m))) (b : EuclideanSpace Real (Fin m)), LE.le (Norm.norm A) P → Set.MapsTo (fun (z : EuclideanSpace Real (Fin m)) => HAdd.hAdd b (DFunLike.coe A z)) T S → OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn (fun (z : EuclideanSpace Real (Fin m)) => v (HAdd.hAdd b (DFunLike.coe A z))) T α (HMul.hMul (OAI.Analysis.PDE.Dirichlet.affineJetConstant P α) N)
public abbrev _RestrCutD_t5 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {u : E → Real} {S : Set E} {α N : Real}, OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn u S α N → ∀ (x : E), Membership.mem S x → LE.le (Norm.norm (fderiv Real u x)) N
public abbrev _RestrCutD_t6 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {u : E → Real} {S : Set E} {α N : Real}, OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn u S α N → ∀ (x : E), Membership.mem S x → ∀ (y : E), Membership.mem S y → LE.le (Norm.norm (HSub.hSub (fderiv Real u x) (fderiv Real u y))) (HMul.hMul N (HPow.hPow (Norm.norm (HSub.hSub x y)) α))
public abbrev _RestrCutD_t7 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {u : E → Real} {S : Set E} {α N : Real}, OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn u S α N → ∀ (x : E), Membership.mem S x → LE.le (Norm.norm (fderiv Real (fderiv Real u) x)) N
public abbrev _RestrCutD_t8 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {u : E → Real} {S : Set E} {α N : Real}, OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn u S α N → ∀ (x : E), Membership.mem S x → ∀ (y : E), Membership.mem S y → LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real u) x) (fderiv Real (fderiv Real u) y))) (HMul.hMul N (HPow.hPow (Norm.norm (HSub.hSub x y)) α))
public abbrev _RestrCutD_t9 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {u : E → Real} {S : Set E} {α N : Real}, OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn u S α N → ∀ (x : E), Membership.mem S x → LE.le (Norm.norm (u x)) N
public abbrev _RestrCutD_t10 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {u : E → Real} {S : Set E} {α N : Real}, OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn u S α N → ∀ (x : E), Membership.mem S x → ∀ (y : E), Membership.mem S y → LE.le (Norm.norm (HSub.hSub (u x) (u y))) (HMul.hMul N (HPow.hPow (Norm.norm (HSub.hSub x y)) α))
public abbrev _RestrCutD_t11 : Prop := ∀ {P α : Real}, LE.le (0 : Real) P → And (LT.lt (0 : Real) (OAI.Analysis.PDE.Dirichlet.affineJetConstant P α)) (And (LE.le (1 : Real) (OAI.Analysis.PDE.Dirichlet.affineJetConstant P α)) (And (LE.le P (OAI.Analysis.PDE.Dirichlet.affineJetConstant P α)) (And (LE.le (HPow.hPow P (2 : Nat)) (OAI.Analysis.PDE.Dirichlet.affineJetConstant P α)) (And (LE.le (HPow.hPow P α) (OAI.Analysis.PDE.Dirichlet.affineJetConstant P α)) (And (LE.le (HMul.hMul (HPow.hPow P α) P) (OAI.Analysis.PDE.Dirichlet.affineJetConstant P α)) (LE.le (HMul.hMul (HPow.hPow P α) (HPow.hPow P (2 : Nat))) (OAI.Analysis.PDE.Dirichlet.affineJetConstant P α)))))))
public abbrev _RestrCutD_t12 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] {u : E → Real} {G : E → E}, ContDiff Real (2 : WithTop ENat) u → ContDiff Real (3 : WithTop ENat) G → ∀ {x : E} {L N : Real}, LE.le (0 : Real) N → LE.le (Norm.norm (fderiv Real u (G x))) N → LE.le (Norm.norm (fderiv Real G x)) L → LE.le (Norm.norm (fderiv Real (fun (z : E) => u (G z)) x)) (HMul.hMul L N)
public abbrev _RestrCutD_t13 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace Real F] {r : E → Real}, ContDiff Real (3 : WithTop ENat) r → (∀ (x : E), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) E Real)) → ∀ {f : E → F} {G : E → ContinuousLinearMap (RingHom.id Real) E F} {H : E → ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E F)} {T : E → ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E F))} {Q : E → ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E F)))}, ContinuousOn f (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real)) → ContinuousOn G (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real)) → ContinuousOn H (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real)) → ContinuousOn T (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real)) → ContinuousOn Q (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real)) → (∀ (x : E), LT.lt (r x) (0 : Real) → HasFDerivAt f (G x) x) → (∀ (x : E), LT.lt (r x) (0 : Real) → HasFDerivAt G (H x) x) → (∀ (x : E), LT.lt (r x) (0 : Real) → HasFDerivAt H (T x) x) → (∀ (x : E), LT.lt (r x) (0 : Real) → HasFDerivAt T (Q x) x) → ContDiffOn Real (4 : WithTop ENat) f (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))
public abbrev _RestrCutD_t14 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] (n : Nat) {S : Set E} {f : E → F} {G : E → ContinuousLinearMap (RingHom.id Real) E F}, ContDiffOn Real (Nat.cast n) G S → (∀ (x : E), Membership.mem S x → HasFDerivWithinAt f (G x) S x) → ContDiffOn Real (HAdd.hAdd (Nat.cast n) (1 : WithTop ENat)) f S
public abbrev _RestrCutD_t15 : Prop := ∀ {E : Type 0} {Y : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup Y] [inst_3 : NormedSpace Real Y] {Ω : Set E}, IsOpen Ω → ∀ {u : Nat → E → Y} {v : E → Y} {G : E → ContinuousLinearMap (RingHom.id Real) E Y} {H : E → ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E Y)} {T : E → ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E Y))}, (∀ (k : Nat), ContDiff Real (3 : WithTop ENat) (u k)) → (∀ (x : E), Membership.mem Ω x → Filter.Tendsto (fun (k : Nat) => u k x) Filter.atTop (nhds (v x))) → TendstoLocallyUniformlyOn (fun (k : Nat) => fderiv Real (u k)) G Filter.atTop Ω → TendstoLocallyUniformlyOn (fun (k : Nat) => fderiv Real (fderiv Real (u k))) H Filter.atTop Ω → TendstoLocallyUniformlyOn (fun (k : Nat) => fderiv Real (fderiv Real (fderiv Real (u k)))) T Filter.atTop Ω → ContDiffOn Real (3 : WithTop ENat) v Ω
public abbrev _RestrCutD_t16 : Prop := ∀ (n : Nat) (k : WithTop ENat), ContDiff Real k (OAI.Analysis.PDE.Dirichlet.detRealOperator (n := n))
public abbrev _RestrCutD_t17 : Prop := ∀ (n : Nat) (k : WithTop ENat), ContDiff Real k (OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (n := n))
public abbrev _RestrCutD_t18 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : InnerProductSpace Real F] (e : LinearIsometryEquiv (RingHom.id Real) E F) (A : F → ContinuousLinearMap (RingHom.id Real) F F), Continuous A → Continuous fun (x : E) => OAI.Analysis.PDE.Dirichlet.isometryConjugate e (A (DFunLike.coe e x))
public abbrev _RestrCutD_t19 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] (η u : E → Real), ContDiff Real (2 : WithTop ENat) η → ContDiff Real (2 : WithTop ENat) u → ∀ {S : Set E} {α A B : Real}, LE.le (0 : Real) A → LE.le (0 : Real) B → OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn η S α A → OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn u S α B → And (∀ (x : E), Membership.mem S x → LE.le (Norm.norm (fderiv Real (fderiv Real fun (y : E) => HMul.hMul (η y) (u y)) x)) (HMul.hMul (HMul.hMul (4 : Real) A) B)) (∀ (x : E), Membership.mem S x → ∀ (y : E), Membership.mem S y → LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real fun (y : E) => HMul.hMul (η y) (u y)) x) (fderiv Real (fderiv Real fun (y : E) => HMul.hMul (η y) (u y)) y))) (HMul.hMul (HMul.hMul (HMul.hMul (8 : Real) A) B) (HPow.hPow (Norm.norm (HSub.hSub x y)) α)))
public abbrev _RestrCutD_t20 : Prop := ∀ {n : Nat} (A : Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q), Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify A) → ∀ {a B lam L : Real}, LE.le (0 : Real) a → LE.le (0 : Real) lam → LE.le (0 : Real) L → And (LE.le a (OAI.LinearAlgebra.Moore.mooreDet n A)) (LE.le (OAI.LinearAlgebra.Moore.mooreDet n A) B) → (∀ (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), And (LE.le (HMul.hMul lam (HPow.hPow (Norm.norm v) (2 : Nat))) (OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol A v)) (LE.le (OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol A v) (HMul.hMul L (HPow.hPow (Norm.norm v) (2 : Nat))))) → ∀ (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), And (LE.le (HMul.hMul (HMul.hMul a lam) (HPow.hPow (Norm.norm v) (2 : Nat))) (Inner.inner Real v (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.detRealOperator A) v))) (LE.le (Inner.inner Real v (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.detRealOperator A) v)) (HMul.hMul (HMul.hMul B L) (HPow.hPow (Norm.norm v) (2 : Nat))))
public abbrev _RestrCutD_t21 : Prop := ∀ {n : Nat} (A : Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q), LinearMap.IsSymmetric (ContinuousLinearMap.toLinearMap (OAI.Analysis.PDE.Dirichlet.detRealOperator A))
public abbrev _RestrCutD_t22 : Prop := ∀ {n : Nat} (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q) {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiff Real (2 : WithTop ENat) f → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (OAI.Analysis.PDE.Elliptic.ellipticTrace (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => OAI.Analysis.PDE.Dirichlet.detRealOperator (A y)) f x) (OAI.Analysis.PDE.Dirichlet.mooreLinearization A f x)
public abbrev _RestrCutD_t23 : Prop := ∀ {n : Nat} (A : Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q), Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify A) → ∀ (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (Inner.inner Real v (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.detRealOperator A) v)) (HMul.hMul (OAI.LinearAlgebra.Moore.mooreDet n A) (OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol A v))
public abbrev _RestrCutD_t24 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : InnerProductSpace Real F] [inst_4 : FiniteDimensional Real E] [inst_5 : FiniteDimensional Real F] (e : LinearIsometryEquiv (RingHom.id Real) E F) (A : F → ContinuousLinearMap (RingHom.id Real) F F) (u : F → Real), ContDiff Real (2 : WithTop ENat) u → ∀ (x : E), Eq (OAI.Analysis.PDE.Elliptic.ellipticTrace (fun (y : E) => OAI.Analysis.PDE.Dirichlet.isometryConjugate e (A (DFunLike.coe e y))) (Function.comp u (DFunLike.coe e)) x) (OAI.Analysis.PDE.Elliptic.ellipticTrace A u (DFunLike.coe e x))
public abbrev _RestrCutD_t25 : Prop := ∀ {E : Type 0} {F : Type 0} {J : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] [Nontrivial E] [inst_4 : NormedAddCommGroup F] [inst_5 : NormedSpace Real F] {r : E → Real}, ContDiff Real (3 : WithTop ENat) r → (∀ (x : E), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) E Real)) → ∀ (f : J → E → F), (∀ (j : J), ContDiff Real (1 : WithTop ENat) (f j)) → ∀ {M : Real}, LE.le (0 : Real) M → (∀ (j : J) (z : E), LE.le (r z) (0 : Real) → LE.le (Norm.norm (fderiv Real (f j) z)) M) → Equicontinuous fun (j : J) (x : Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))) => f j (Subtype.val x)
public abbrev _RestrCutD_t26 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {Ω K : Set F}, IsOpen Ω → ∀ (hΩK : LE.le Ω K) {α : Real}, LE.le (0 : Real) α → ∀ (e : LinearIsometryEquiv (RingHom.id Real) E F) (u : F → Real), ContDiff Real (3 : WithTop ENat) u → ∀ (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := Real) hΩK α), (∀ (x : Set.Elem K), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) x) (u (Subtype.val x))) → (∀ (x : Set.Elem K), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U) x) (fderiv Real u (Subtype.val x))) → (∀ (x : Set.Elem K), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U) x) (fderiv Real (fderiv Real u) (Subtype.val x))) → Exists fun (V : OAI.Analysis.Normed.Function.Holder.C2Holder (Set.preimage_mono hΩK) α) => And (ContDiff Real (3 : WithTop ENat) (Function.comp u (DFunLike.coe e))) (And (Eq (Norm.norm V) (Norm.norm U)) (And (∀ (x : Set.Elem (Set.preimage (DFunLike.coe e) K)), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.value V) x) (u (DFunLike.coe e (Subtype.val x)))) (And (∀ (x : Set.Elem (Set.preimage (DFunLike.coe e) K)), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative V) x) (fderiv Real (Function.comp u (DFunLike.coe e)) (Subtype.val x))) (∀ (x : Set.Elem (Set.preimage (DFunLike.coe e) K)), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative V) x) (fderiv Real (fderiv Real (Function.comp u (DFunLike.coe e))) (Subtype.val x))))))
public abbrev _RestrCutD_t27 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] (G : E → E), ContDiff Real (3 : WithTop ENat) G → ∀ {S Ω K : Set E}, IsCompact S → Convex Real S → Set.MapsTo G S K → ∀ {hΩK : LE.le Ω K} {α : Real}, LE.le (0 : Real) α → LE.le α (1 : Real) → Exists fun (B : Real) => And (LT.lt (0 : Real) B) (∀ (u : E → Real), ContDiff Real (2 : WithTop ENat) u → ∀ (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := Real) hΩK α), (∀ (x : Set.Elem K), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) x) (u (Subtype.val x))) → (∀ (x : Set.Elem K), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U) x) (fderiv Real u (Subtype.val x))) → (∀ (x : Set.Elem K), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U) x) (fderiv Real (fderiv Real u) (Subtype.val x))) → OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn (fun (x : E) => u (G x)) S α (HMul.hMul B (Norm.norm U)))
public abbrev _RestrCutD_t28 : Prop := ∀ {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {r : E → ℝ} (hr : ContDiff ℝ 3 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) (u : ℕ → E → ℝ) (hu : ∀ k, ContDiff ℝ 3 (u k)) (v : E → ℝ) (hv : ∀ x, r x < 0 → Filter.Tendsto (fun k => u k x) Filter.atTop (𝓝 (v x))) {α C M₀ M₁ M₂ M₃ : ℝ} (hα : 0 < α) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (h₀ : ∀ k x, r x ≤ 0 → ‖u k x‖ ≤ M₀) (h₁ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (u k) x‖ ≤ M₁) (h₂ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M₂) (h₃ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x‖ ≤ M₃) (hholder : ∀ k x, r x ≤ 0 → ∀ y, r y ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x - fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) y‖ ≤ C*dist x y^α), ContDiffOn ℝ 3 v {x | r x < 0} ∧ ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α, ‖T‖ ≤ max M₃ C ∧ ∀ x (hx : r x < 0), OAI.Analysis.Normed.Function.Holder.HolderMap.value T ⟨x, hx.le⟩ = fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x
public abbrev _RestrCutD_t29 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] [Nontrivial E] {r : E → Real}, ContDiff Real (3 : WithTop ENat) r → (∀ (x : E), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) E Real)) → ∀ {K : Set E}, IsCompact K → LE.le K (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real)) → ∀ (u : Nat → E → Real), (∀ (k : Nat), ContDiff Real (2 : WithTop ENat) (u k)) → ∀ {α C M₀ M₁ M₂ : Real}, LT.lt (0 : Real) α → LE.le (0 : Real) M₁ → LE.le (0 : Real) M₂ → (∀ (k : Nat) (x : E), LE.le (r x) (0 : Real) → LE.le (Norm.norm (u k x)) M₀) → (∀ (k : Nat) (x : E), LE.le (r x) (0 : Real) → LE.le (Norm.norm (fderiv Real (u k) x)) M₁) → (∀ (k : Nat) (x : E), LE.le (r x) (0 : Real) → LE.le (Norm.norm (fderiv Real (fderiv Real (u k)) x)) M₂) → (∀ (k : Nat) (x : E), LE.le (r x) (0 : Real) → ∀ (y : E), LE.le (r y) (0 : Real) → LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real (u k)) x) (fderiv Real (fderiv Real (u k)) y))) (HMul.hMul C (HPow.hPow (Dist.dist x y) α))) → Exists fun (v : Set.Elem K → Real) => Exists fun (G : Set.Elem K → ContinuousLinearMap (RingHom.id Real) E Real) => Exists fun (H : Set.Elem K → ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E Real)) => And (Continuous v) (And (Continuous G) (And (Continuous H) (Exists fun (φ : Nat → Nat) => And (StrictMono φ) (And (TendstoUniformly (fun (k : Nat) (x : Set.Elem K) => u (φ k) (Subtype.val x)) v Filter.atTop) (And (TendstoUniformly (fun (k : Nat) (x : Set.Elem K) => fderiv Real (u (φ k)) (Subtype.val x)) G Filter.atTop) (TendstoUniformly (fun (k : Nat) (x : Set.Elem K) => fderiv Real (fderiv Real (u (φ k))) (Subtype.val x)) H Filter.atTop))))))
public abbrev _RestrCutD_t30 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] (η : E → Real), ContDiff Real (3 : WithTop ENat) η → ∀ {S : Set E}, IsCompact S → ∀ {α : Real}, LE.le (0 : Real) α → LE.le α (1 : Real) → Exists fun (A : Real) => And (LT.lt (0 : Real) A) (OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn η S α A)
public abbrev _RestrCutD_t31 : Prop := ∀ {E : Type 0} {Y : Type 0} {Z : Type 0} {W : Type 0} [inst : PseudoMetricSpace E] [LocallyCompactSpace E] [SecondCountableTopology E] [inst_3 : NormedAddCommGroup Y] [ProperSpace Y] [SecondCountableTopology Y] [inst_6 : NormedAddCommGroup Z] [ProperSpace Z] [SecondCountableTopology Z] [inst_9 : NormedAddCommGroup W] [ProperSpace W] [SecondCountableTopology W] (f : Nat → E → Y) (g : Nat → E → Z) (h : Nat → E → W), (∀ (k : Nat), Continuous (f k)) → (∀ (k : Nat), Continuous (g k)) → (∀ (k : Nat), Continuous (h k)) → ∀ {A B C : Real}, (∀ (k : Nat) (x : E), LE.le (Norm.norm (f k x)) A) → (∀ (k : Nat) (x : E), LE.le (Norm.norm (g k x)) B) → (∀ (k : Nat) (x : E), LE.le (Norm.norm (h k x)) C) → Equicontinuous f → Equicontinuous g → Equicontinuous h → Exists fun (v : E → Y) => Exists fun (G : E → Z) => Exists fun (H : E → W) => And (Continuous v) (And (Continuous G) (And (Continuous H) (Exists fun (φ : Nat → Nat) => And (StrictMono φ) (And (TendstoLocallyUniformly (fun (k : Nat) => f (φ k)) v Filter.atTop) (And (TendstoLocallyUniformly (fun (k : Nat) => g (φ k)) G Filter.atTop) (TendstoLocallyUniformly (fun (k : Nat) => h (φ k)) H Filter.atTop))))))
public abbrev _RestrCutD_t32 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace Real F] {r : E → Real}, ContDiff Real (3 : WithTop ENat) r → (∀ (x : E), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) E Real)) → ∀ {f : E → F} {A : E → ContinuousLinearMap (RingHom.id Real) E F}, ContinuousOn f (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real)) → ContinuousOn A (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real)) → (∀ (x : E), LT.lt (r x) (0 : Real) → HasFDerivAt f (A x) x) → ∀ {a : E}, LE.le (r a) (0 : Real) → HasFDerivWithinAt f (A a) (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real)) a
public abbrev _RestrCutD_t33 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedAddCommGroup F] (f : E → F) (T : Set E) (x₀ : E) {r R α C M : Real}, LT.lt r R → LE.le (0 : Real) α → LE.le (0 : Real) C → LE.le (0 : Real) M → (∀ (x : E), Membership.mem T x → Not (Membership.mem (Metric.closedBall x₀ r) x) → Eq (f x) (0 : F)) → (∀ (x : E), Membership.mem T x → LE.le (Norm.norm (f x)) M) → (∀ (x : E), Membership.mem (Inter.inter T (Metric.closedBall x₀ R)) x → ∀ (y : E), Membership.mem (Inter.inter T (Metric.closedBall x₀ R)) y → LE.le (Norm.norm (HSub.hSub (f x) (f y))) (HMul.hMul C (HPow.hPow (Norm.norm (HSub.hSub x y)) α))) → ∀ (x : E), Membership.mem T x → ∀ (y : E), Membership.mem T y → LE.le (Norm.norm (HSub.hSub (f x) (f y))) (HMul.hMul (HAdd.hAdd C (HDiv.hDiv (HMul.hMul (2 : Real) M) (HPow.hPow (HSub.hSub R r) α))) (HPow.hPow (Norm.norm (HSub.hSub x y)) α))
public abbrev _RestrCutD_t34 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : InnerProductSpace Real F] (e : LinearIsometryEquiv (RingHom.id Real) E F) (A : ContinuousLinearMap (RingHom.id Real) F F) (v w : E), Eq (Inner.inner Real (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.isometryConjugate e A) v) w) (Inner.inner Real (DFunLike.coe A (DFunLike.coe e v)) (DFunLike.coe e w))
public abbrev _RestrCutD_t35 : Prop := ∀ {m : Nat}, LE.le (3 : Nat) m → ∀ {Ω K : Set (EuclideanSpace Real (Fin m))} {hΩK : LE.le Ω K} {α ell Λ N ρ : Real}, LT.lt (0 : Real) α → LT.lt α (1 : Real) → LT.lt (0 : Real) ell → LE.le (0 : Real) Λ → LE.le (0 : Real) N → LT.lt (0 : Real) ρ → ∀ (x₀ : EuclideanSpace Real (Fin m)), LE.le (Metric.closedBall x₀ ρ) K → Exists fun (δ : Real) => And (GT.gt δ (0 : Real)) (∀ (ε : Real), GT.gt ε (0 : Real) → Exists fun (D : Real) => And (GT.gt D (0 : Real)) (∀ (A : EuclideanSpace Real (Fin m) → ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) (EuclideanSpace Real (Fin m))), (∀ (x : EuclideanSpace Real (Fin m)), Membership.mem K x → LinearMap.IsSymmetric (ContinuousLinearMap.toLinearMap (A x))) → (∀ (x : EuclideanSpace Real (Fin m)), Membership.mem K x → LE.le (Norm.norm (A x)) N) → (∀ (x : EuclideanSpace Real (Fin m)), Membership.mem K x → ∀ (y : EuclideanSpace Real (Fin m)), Membership.mem K y → LE.le (Norm.norm (HSub.hSub (A x) (A y))) (HMul.hMul N (HPow.hPow (Norm.norm (HSub.hSub x y)) α))) → (∀ (z : EuclideanSpace Real (Fin m)), LE.le (HMul.hMul ell (HPow.hPow (Norm.norm z) (2 : Nat))) (Inner.inner Real z (DFunLike.coe (A x₀) z))) → (∀ (z : EuclideanSpace Real (Fin m)), LE.le (Inner.inner Real z (DFunLike.coe (A x₀) z)) (HMul.hMul Λ (HPow.hPow (Norm.norm z) (2 : Nat)))) → ∀ (u : EuclideanSpace Real (Fin m) → Real), ContDiff Real (3 : WithTop ENat) u → ∀ (F : EuclideanSpace Real (Fin m) → Real) (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := Real) hΩK α), (∀ (x : Set.Elem K), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) x) (u (Subtype.val x))) → (∀ (x : Set.Elem K), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U) x) (fderiv Real u (Subtype.val x))) → (∀ (x : Set.Elem K), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U) x) (fderiv Real (fderiv Real u) (Subtype.val x))) → ∀ (B M : Real), LE.le (0 : Real) B → LE.le (0 : Real) M → (∀ (x : EuclideanSpace Real (Fin m)), Membership.mem K x → LE.le (Norm.norm (u x)) M) → (∀ (x : EuclideanSpace Real (Fin m)), Membership.mem K x → LE.le (Norm.norm (F x)) B) → (∀ (x : EuclideanSpace Real (Fin m)), Membership.mem K x → ∀ (y : EuclideanSpace Real (Fin m)), Membership.mem K y → LE.le (Norm.norm (HSub.hSub (F x) (F y))) (HMul.hMul B (HPow.hPow (Norm.norm (HSub.hSub x y)) α))) → (∀ (x : EuclideanSpace Real (Fin m)), Membership.mem K x → Eq (OAI.Analysis.PDE.Elliptic.ellipticTrace A u x) (F x)) → And (∀ (x : EuclideanSpace Real (Fin m)), Membership.mem (Metric.closedBall x₀ δ) x → And (LE.le (Norm.norm (u x)) (HAdd.hAdd (HMul.hMul ε (Norm.norm U)) (HMul.hMul D (HAdd.hAdd B M)))) (And (LE.le (Norm.norm (fderiv Real u x)) (HAdd.hAdd (HMul.hMul ε (Norm.norm U)) (HMul.hMul D (HAdd.hAdd B M)))) (LE.le (Norm.norm (fderiv Real (fderiv Real u) x)) (HAdd.hAdd (HMul.hMul ε (Norm.norm U)) (HMul.hMul D (HAdd.hAdd B M)))))) (∀ (x : EuclideanSpace Real (Fin m)), Membership.mem (Metric.closedBall x₀ δ) x → ∀ (y : EuclideanSpace Real (Fin m)), Membership.mem (Metric.closedBall x₀ δ) y → LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real u) x) (fderiv Real (fderiv Real u) y))) (HMul.hMul (HAdd.hAdd (HMul.hMul ε (Norm.norm U)) (HMul.hMul D (HAdd.hAdd B M))) (HPow.hPow (Norm.norm (HSub.hSub x y)) α)))))
public abbrev _RestrCutD_t36 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : InnerProductSpace Real F] (e : LinearIsometryEquiv (RingHom.id Real) E F) (A B : ContinuousLinearMap (RingHom.id Real) F F), Eq (ContinuousLinearMap.comp (OAI.Analysis.PDE.Dirichlet.isometryConjugate e A) (OAI.Analysis.PDE.Dirichlet.isometryConjugate e B)) (OAI.Analysis.PDE.Dirichlet.isometryConjugate e (ContinuousLinearMap.comp A B))
public abbrev _RestrCutD_t37 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : InnerProductSpace Real F] (e : LinearIsometryEquiv (RingHom.id Real) E F) (A : F → ContinuousLinearMap (RingHom.id Real) F F) {K : Set F} {M α : Real}, (∀ (x : F), Membership.mem K x → ∀ (y : F), Membership.mem K y → LE.le (Norm.norm (HSub.hSub (A x) (A y))) (HMul.hMul M (HPow.hPow (Dist.dist x y) α))) → ∀ {x y : E}, Membership.mem (Set.preimage (DFunLike.coe e) K) x → Membership.mem (Set.preimage (DFunLike.coe e) K) y → LE.le (Norm.norm (HSub.hSub (OAI.Analysis.PDE.Dirichlet.isometryConjugate e (A (DFunLike.coe e x))) (OAI.Analysis.PDE.Dirichlet.isometryConjugate e (A (DFunLike.coe e y))))) (HMul.hMul M (HPow.hPow (Dist.dist x y) α))
public abbrev _RestrCutD_t38 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : InnerProductSpace Real F] (e : LinearIsometryEquiv (RingHom.id Real) E F) (A : ContinuousLinearMap (RingHom.id Real) F F), LinearMap.IsSymmetric (ContinuousLinearMap.toLinearMap A) → LinearMap.IsSymmetric (ContinuousLinearMap.toLinearMap (OAI.Analysis.PDE.Dirichlet.isometryConjugate e A))
public abbrev _RestrCutD_t39 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : InnerProductSpace Real F] (e : LinearIsometryEquiv (RingHom.id Real) E F) (A B : ContinuousLinearMap (RingHom.id Real) F F), Eq (OAI.Analysis.PDE.Dirichlet.isometryConjugate e (HSub.hSub A B)) (HSub.hSub (OAI.Analysis.PDE.Dirichlet.isometryConjugate e A) (OAI.Analysis.PDE.Dirichlet.isometryConjugate e B))
public abbrev _RestrCutD_t40 : Prop := ∀ {E P V F ι : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] (e : E ≃L[ℝ] P × V) (b : Module.Basis ι ℝ P) {K : Set V} (hK : IsCompact K) {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) {α : ℝ} (hα : 0 < α) {I : Type 0} (g : I → E → F) (hg : ∀ i, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (g i)) (v : I → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α) (hv : ∀ i x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (v i) x = g i x) (N : I → ℝ) (hN : ∀ i, 0 ≤ N i) (hlocal : ∀ x : ↥(Metric.cthickening 1 (OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}), ∃ ρ > 0, ∀ ε > 0, ∃ D > 0, ∀ i (y : ↥(Metric.cthickening 1 (OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b K r) ∩ {x | r x ≤ 0})), dist y x ≤ ρ → ‖g i y‖ ≤ ε * ‖v i‖ + D * N i ∧ ∀ z : ↥(Metric.cthickening 1 (OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}), dist z x ≤ ρ → ‖g i y-g i z‖ ≤ (ε * ‖v i‖ + D * N i) * dist y z ^ α), ∃ C > 0, ∀ i, ‖v i‖ ≤ C * N i
public abbrev _RestrCutD_t41 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {F : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] [inst_6 : NormedAddCommGroup F] [inst_7 : NormedSpace Real F] [inst_8 : Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P) {K : Set V} {r : E → Real}, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r → (∀ (x : E), LE.le (r x) (0 : Real) → Membership.mem K (Prod.snd (DFunLike.coe e x))) → ∀ {α M : Real}, LE.le (0 : Real) α → LE.le (0 : Real) M → ∀ (g : E → F), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g → ∀ (v : OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))) F α), (∀ (x : Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value v) x) (g (Subtype.val x))) → (∀ (x : E), Membership.mem (Inter.inter (Metric.cthickening (1 : Real) (OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b K r)) (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))) x → LE.le (Norm.norm (g x)) M) → (∀ (x : E), Membership.mem (Inter.inter (Metric.cthickening (1 : Real) (OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b K r)) (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))) x → ∀ (y : E), Membership.mem (Inter.inter (Metric.cthickening (1 : Real) (OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b K r)) (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))) y → LE.le (Norm.norm (HSub.hSub (g x) (g y))) (HMul.hMul M (HPow.hPow (Dist.dist x y) α))) → LE.le (Norm.norm v) (HMul.hMul (3 : Real) M)
public abbrev _RestrCutD_t42 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {F : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] [inst_6 : NormedAddCommGroup F] [inst_7 : Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P) {K : Set V} {r : E → Real}, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r → (∀ (x : E), LE.le (r x) (0 : Real) → Membership.mem K (Prod.snd (DFunLike.coe e x))) → ∀ (g : E → F), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g → ∀ {M : Real}, (∀ (x : E), Membership.mem (Inter.inter (Metric.cthickening (1 : Real) (OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b K r)) (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))) x → LE.le (Norm.norm (g x)) M) → ∀ (x : E), LE.le (r x) (0 : Real) → LE.le (Norm.norm (g x)) M
public abbrev _RestrCutD_t43 : Prop := ∀ {d R α : Real}, LE.le (0 : Real) d → LE.le (0 : Real) R → LE.le d R → LE.le (0 : Real) α → LE.le α (1 : Real) → LE.le d (HMul.hMul (HAdd.hAdd (1 : Real) R) (HPow.hPow d α))
public abbrev _RestrCutD_t44 : Prop := ∀ {E : Type 0} {Y : Type 0} [inst : TopologicalSpace E] [inst_1 : UniformSpace Y] [inst_2 : Zero Y] {Ω : Set E} {u : Nat → E → Y} {v : Set.Elem Ω → Y}, TendstoLocallyUniformly (fun (k : Nat) (x : Set.Elem Ω) => u k (Subtype.val x)) v Filter.atTop → TendstoLocallyUniformlyOn u (OAI.Analysis.PDE.Dirichlet.zeroExtend v) Filter.atTop Ω
public abbrev _RestrCutD_t45 : Prop := ∀ {n : Nat} (A B : Matrix (Fin n) (Fin n) (Quaternion Real)), Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify A) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify B) → LE.le (HSub.hSub (Real.log (OAI.LinearAlgebra.Moore.mooreDet n B)) (Real.log (OAI.LinearAlgebra.Moore.mooreDet n A))) (HDiv.hDiv (OAI.LinearAlgebra.Moore.mooreDifferential n A (HSub.hSub B A)) (OAI.LinearAlgebra.Moore.mooreDet n A))
public abbrev _RestrCutD_t46 : Prop := ∀ {I : Type 0} {J : Type 0} [inst : Fintype I] [inst_1 : Fintype J] (e : Equiv I J) {A : Matrix J J Real}, Matrix.PosDef A → Matrix.PosDef (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.matrixReindexCLM e) A)
public abbrev _RestrCutD_t47 : Prop := ∀ {n : Nat} {ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiff Real (3 : WithTop ENat) ψ → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (q : Prod (Fin n) (Fin (4 : Nat))), Eq (Finset.sum Finset.univ fun (p : Prod (Fin n) (Fin (4 : Nat))) => DFunLike.coe (fderiv Real (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) p q) x) (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) (0 : Real)
public abbrev _RestrCutD_t48 : Prop := ∀ {n : Nat} (A : Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q) (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (dotProduct (Star.star (WithLp.ofLp v)) (Matrix.mulVec (OAI.Analysis.PDE.Dirichlet.mooreRealMatrix A) (WithLp.ofLp v))) (Inner.inner Real v (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.detRealOperator A) v))
public abbrev _RestrCutD_t49 : Prop := ∀ {n : Nat} (A : Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q), Matrix.IsSymm (OAI.Analysis.PDE.Dirichlet.mooreRealMatrix A)
public abbrev _RestrCutD_t50 : Prop := ∀ {n : Nat} (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q) {w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)}, ContDiffAt Real (2 : WithTop ENat) w x → Eq (OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator (fun (y : EuclideanSpace Real (Prod (Fin n) (Fin (4 : Nat)))) => OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (A y)) w x) (OAI.Analysis.PDE.Dirichlet.mooreLinearization A w x)
public abbrev _RestrCutD_t51 : Prop := ∀ {n : Nat} (A : Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q), Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify A) → Matrix.PosDef (OAI.Analysis.PDE.Dirichlet.mooreRealMatrix A)
public abbrev _RestrCutD_t52 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] (e : LinearIsometryEquiv (RingHom.id Real) E F) (u : F → Real), Differentiable Real u → ∀ (x : E), Eq (Norm.norm (fderiv Real (Function.comp u (DFunLike.coe e)) x)) (Norm.norm (fderiv Real u (DFunLike.coe e x)))
public abbrev _RestrCutD_t53 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] (e : LinearIsometryEquiv (RingHom.id Real) E F) (u : F → Real), Differentiable Real u → ∀ (x : E), LE.le (Norm.norm (fderiv Real (Function.comp u (DFunLike.coe e)) x)) (Norm.norm (fderiv Real u (DFunLike.coe e x)))
public abbrev _RestrCutD_t54 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : InnerProductSpace Real F] (e : LinearIsometryEquiv (RingHom.id Real) E F) (A : ContinuousLinearMap (RingHom.id Real) F F), Eq (Norm.norm (OAI.Analysis.PDE.Dirichlet.isometryConjugate e A)) (Norm.norm A)
public abbrev _RestrCutD_t55 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] (e : LinearIsometryEquiv (RingHom.id Real) E F) (u : F → Real), ContDiff Real (2 : WithTop ENat) u → ∀ (x : E), Eq (Norm.norm (fderiv Real (fderiv Real (Function.comp u (DFunLike.coe e))) x)) (Norm.norm (fderiv Real (fderiv Real u) (DFunLike.coe e x)))
public abbrev _RestrCutD_t56 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] (e : LinearIsometryEquiv (RingHom.id Real) E F) (u : F → Real), ContDiff Real (2 : WithTop ENat) u → ∀ (x : E), LE.le (Norm.norm (fderiv Real (fderiv Real (Function.comp u (DFunLike.coe e))) x)) (Norm.norm (fderiv Real (fderiv Real u) (DFunLike.coe e x)))
public abbrev _RestrCutD_t57 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] (e : LinearIsometryEquiv (RingHom.id Real) E F) (u : F → Real), ContDiff Real (2 : WithTop ENat) u → ∀ (x y : E), Eq (Norm.norm (HSub.hSub (fderiv Real (fderiv Real (Function.comp u (DFunLike.coe e))) x) (fderiv Real (fderiv Real (Function.comp u (DFunLike.coe e))) y))) (Norm.norm (HSub.hSub (fderiv Real (fderiv Real u) (DFunLike.coe e x)) (fderiv Real (fderiv Real u) (DFunLike.coe e y))))
public abbrev _RestrCutD_t58 : Prop := ∀ {E : Type 0} {Y : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup Y] [inst_3 : NormedSpace Real Y] {Ω : Set E}, IsOpen Ω → ∀ {u : Nat → E → Y} {v : E → Y} {G : E → ContinuousLinearMap (RingHom.id Real) E Y} {H : E → ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E Y)} {T : E → ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E Y))}, (∀ (k : Nat), ContDiff Real (3 : WithTop ENat) (u k)) → (∀ (x : E), Membership.mem Ω x → Filter.Tendsto (fun (k : Nat) => u k x) Filter.atTop (nhds (v x))) → TendstoLocallyUniformlyOn (fun (k : Nat) => fderiv Real (u k)) G Filter.atTop Ω → TendstoLocallyUniformlyOn (fun (k : Nat) => fderiv Real (fderiv Real (u k))) H Filter.atTop Ω → TendstoLocallyUniformlyOn (fun (k : Nat) => fderiv Real (fderiv Real (fderiv Real (u k)))) T Filter.atTop Ω → ∀ (x : E), Membership.mem Ω x → Eq (fderiv Real (fderiv Real (fderiv Real v)) x) (T x)
public abbrev _RestrCutD_t59 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (v : E), Eq (Norm.norm v) (1 : Real) → ∀ {u : E → Real} {G : Real}, (∀ (x : E), Membership.mem (OAI.Analysis.PDE.Elliptic.closedHalfBall v) x → DifferentiableAt Real u x) → (∀ (x : E), Membership.mem (OAI.Analysis.PDE.Elliptic.closedHalfBall v) x → LE.le (Norm.norm (fderiv Real u x)) G) → (∀ (x : E), LE.le (Norm.norm x) (1 : Real) → Eq (Inner.inner Real v x) (0 : Real) → Eq (u x) (0 : Real)) → ∀ (x : E), Membership.mem (OAI.Analysis.PDE.Elliptic.closedHalfBall v) x → And (LE.le (HMul.hMul (Neg.neg G) (Inner.inner Real v x)) (u x)) (LE.le (u x) (HMul.hMul G (Inner.inner Real v x)))
public abbrev _RestrCutD_t60 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] {G : E → E}, ContDiff Real (2 : WithTop ENat) G → ∀ (u : E → Real) (z z' : E), LE.le (Norm.norm (HSub.hSub (OAI.Analysis.PDE.Elliptic.chartCurvature u G z) (OAI.Analysis.PDE.Elliptic.chartCurvature u G z'))) (HAdd.hAdd (HMul.hMul (Norm.norm (HSub.hSub (fderiv Real u (G z)) (fderiv Real u (G z')))) (Norm.norm (fderiv Real (fderiv Real G) z))) (HMul.hMul (Norm.norm (fderiv Real u (G z'))) (Norm.norm (HSub.hSub (fderiv Real (fderiv Real G) z) (fderiv Real (fderiv Real G) z')))))
public abbrev _RestrCutD_t61 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] {u : E → Real} {G : E → E} {S : Set E} {V : Real}, ContDiff Real (2 : WithTop ENat) u → ContDiff Real (3 : WithTop ENat) G → Convex Real S → LE.le (0 : Real) V → (∀ (z : E), Membership.mem S z → LE.le (Norm.norm (fderiv Real u (G z))) V) → (∀ (z : E), Membership.mem S z → LE.le (Norm.norm (fderiv Real (gradient u) (G z))) V) → (∀ (z : E), Membership.mem S z → LE.le (Norm.norm (fderiv Real G z)) V) → (∀ (z : E), Membership.mem S z → LE.le (Norm.norm (iteratedFDeriv Real (2 : Nat) G z)) V) → (∀ (z : E), Membership.mem S z → LE.le (Norm.norm (iteratedFDeriv Real (3 : Nat) G z)) V) → ∀ {z z' : E}, Membership.mem S z → Membership.mem S z' → LE.le (Norm.norm (HSub.hSub (OAI.Analysis.PDE.Elliptic.chartCurvature u G z) (OAI.Analysis.PDE.Elliptic.chartCurvature u G z'))) (HMul.hMul (HAdd.hAdd (HPow.hPow V (3 : Nat)) (HPow.hPow V (2 : Nat))) (Norm.norm (HSub.hSub z z')))
public abbrev _RestrCutD_t62 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] {u : E → Real} {G : E → E} {z : E} {L N : Real}, ContDiffAt Real (2 : WithTop ENat) G z → LE.le (0 : Real) N → LE.le (Norm.norm (fderiv Real u (G z))) N → LE.le (Norm.norm (iteratedFDeriv Real (2 : Nat) G z)) L → LE.le (Norm.norm (OAI.Analysis.PDE.Elliptic.chartCurvature u G z)) (HMul.hMul L N)
public abbrev _RestrCutD_t63 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (F P : E → E) (e y : E), Eq (OAI.Analysis.PDE.Elliptic.chartTangentField F P e y) (DFunLike.coe (fderiv Real F (P y)) e)
public abbrev _RestrCutD_t64 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] {F P : E → E} {u : E → Real}, Differentiable Real F → Differentiable Real u → ∀ (e z : E), Eq (P (F z)) z → Eq (OAI.Analysis.PDE.Elliptic.fieldDerivative u (OAI.Analysis.PDE.Elliptic.chartTangentField F P e) (F z)) (DFunLike.coe (fderiv Real (fun (y : E) => u (F y)) z) e)
public abbrev _RestrCutD_t65 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] {F P : E → E} {u : E → Real}, ContDiff Real (3 : WithTop ENat) F → ContDiff Real (3 : WithTop ENat) P → ContDiff Real (3 : WithTop ENat) u → ∀ (e v z : E), Filter.EventuallyEq (nhds z) (fun (y : E) => P (F y)) id → Eq (OAI.Analysis.PDE.Elliptic.chartFieldNormal u (OAI.Analysis.PDE.Elliptic.chartTangentField F P e) F v z) (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real fun (y : E) => u (F y)) z) v) e)
public abbrev _RestrCutD_t66 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] {u : E → Real} {G : E → E} {S : Set E} {V : Real}, ContDiff Real (2 : WithTop ENat) u → ContDiff Real (3 : WithTop ENat) G → Convex Real S → LE.le (0 : Real) V → (∀ (z : E), Membership.mem S z → LE.le (Norm.norm (fderiv Real u (G z))) V) → (∀ (z : E), Membership.mem S z → LE.le (Norm.norm (fderiv Real (gradient u) (G z))) V) → (∀ (z : E), Membership.mem S z → LE.le (Norm.norm (fderiv Real G z)) V) → (∀ (z : E), Membership.mem S z → LE.le (Norm.norm (iteratedFDeriv Real (2 : Nat) G z)) V) → (∀ (z : E), Membership.mem S z → LE.le (Norm.norm (iteratedFDeriv Real (3 : Nat) G z)) V) → ∀ {z z' : E}, Membership.mem S z → Membership.mem S z' → ∀ (Q : ContinuousLinearMap (RingHom.id Real) E E), LE.le (Norm.norm Q) V → Eq (ContinuousLinearMap.comp (fderiv Real G z) Q) (ContinuousLinearMap.id Real E) → LE.le (Norm.norm (HSub.hSub (HSub.hSub (fderiv Real (gradient u) (G z)) (fderiv Real (gradient u) (G z'))) (OAI.Analysis.PDE.Elliptic.hessianCongruence Q (HSub.hSub (fderiv Real (gradient fun (y : E) => u (G y)) z) (fderiv Real (gradient fun (y : E) => u (G y)) z'))))) (HMul.hMul (HAdd.hAdd (HMul.hMul (3 : Real) (HPow.hPow V (5 : Nat))) (HPow.hPow V (4 : Nat))) (Norm.norm (HSub.hSub z z')))
public abbrev _RestrCutD_t67 : Prop := ∀ {X : Type 0} {E : Type 0} {P : Type 0} [inst : PseudoMetricSpace X] [inst_1 : NormedAddCommGroup E] {K : Set X}, IsCompact K → ∀ (F : P → X → E) (N : P → Real), (∀ (p : P), LE.le (0 : Real) (N p)) → ∀ {α : Real}, LT.lt (0 : Real) α → (∀ (x : X), Membership.mem K x → Exists fun (r : Real) => Exists fun (C : Real) => And (LT.lt (0 : Real) r) (And (LT.lt (0 : Real) C) (∀ (p : P) (y : X), Membership.mem K y → LE.le (Dist.dist y x) r → And (LE.le (Norm.norm (F p y)) (HMul.hMul C (N p))) (∀ (z : X), Membership.mem K z → LE.le (Dist.dist z x) r → LE.le (Norm.norm (HSub.hSub (F p y) (F p z))) (HMul.hMul (HMul.hMul C (N p)) (HPow.hPow (Dist.dist y z) α)))))) → Exists fun (C : Real) => And (LT.lt (0 : Real) C) (And (∀ (p : P) (x : X), Membership.mem K x → LE.le (Norm.norm (F p x)) (HMul.hMul C (N p))) (∀ (p : P) (x : X), Membership.mem K x → ∀ (y : X), Membership.mem K y → LE.le (Norm.norm (HSub.hSub (F p x) (F p y))) (HMul.hMul (HMul.hMul C (N p)) (HPow.hPow (Dist.dist x y) α))))
public abbrev _RestrCutD_t68 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] {F P : E → E}, ContDiff Real (3 : WithTop ENat) F → ContDiff Real (3 : WithTop ENat) P → ∀ (e : E), ContDiff Real (2 : WithTop ENat) (OAI.Analysis.PDE.Elliptic.chartTangentField F P e)
public abbrev _RestrCutD_t69 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {u : E → Real} {T : E → E} {m n : WithTop ENat}, ContDiff Real n u → ContDiff Real m T → LE.le (HAdd.hAdd m (1 : WithTop ENat)) n → ContDiff Real m (OAI.Analysis.PDE.Elliptic.fieldDerivative u T)
public abbrev _RestrCutD_t70 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (v : E), Convex Real (OAI.Analysis.PDE.Elliptic.closedHalfBall v)
public abbrev _RestrCutD_t71 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {u : E → Real} {T : E → E}, ContDiff Real (2 : WithTop ENat) u → Differentiable Real T → ∀ (v x : E), Eq (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) v x) (HAdd.hAdd (DFunLike.coe (fderiv Real u x) (DFunLike.coe (fderiv Real T x) v)) (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real u) x) v) (T x)))
public abbrev _RestrCutD_t72 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] (A : E → ContinuousLinearMap (RingHom.id Real) E E) {G P : E → E} {u : E → Real} {y : E}, DifferentiableAt Real P (G y) → ContDiffAt Real (2 : WithTop ENat) G y → ContDiffAt Real (2 : WithTop ENat) u (G y) → Filter.EventuallyEq (nhds y) (fun (z : E) => P (G z)) id → Eq (OAI.Analysis.PDE.Elliptic.ellipticTrace (fun (z : E) => OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (fderiv Real P (G z)) (A (G z))) (fun (z : E) => u (G z)) y) (HAdd.hAdd (OAI.Analysis.PDE.Elliptic.ellipticTrace A u (G y)) (DFunLike.coe (fderiv Real (fun (z : E) => u (G z)) y) (OAI.Analysis.PDE.Elliptic.inverseChartDrift A G P y)))
public abbrev _RestrCutD_t73 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] (A : E → ContinuousLinearMap (RingHom.id Real) E E) {f g : E → Real}, ContDiff Real (2 : WithTop ENat) f → ContDiff Real (2 : WithTop ENat) g → ∀ (x : E), Eq (OAI.Analysis.PDE.Elliptic.ellipticTrace A (fun (y : E) => HSub.hSub (f y) (g y)) x) (HSub.hSub (OAI.Analysis.PDE.Elliptic.ellipticTrace A f x) (OAI.Analysis.PDE.Elliptic.ellipticTrace A g x))
public abbrev _RestrCutD_t74 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] (G P : E → E), ContDiff Real (2 : WithTop ENat) G → ContDiff Real (2 : WithTop ENat) P → ∀ {S : Set E}, IsCompact S → Convex Real S → (∀ (x : E), Membership.mem S x → ∀ (y : E), Membership.mem S y → LE.le (Norm.norm (HSub.hSub x y)) (1 : Real)) → ∀ {α : Real}, LE.le (0 : Real) α → LE.le α (1 : Real) → Exists fun (C : Real) => And (LT.lt (0 : Real) C) (∀ (A : E → ContinuousLinearMap (RingHom.id Real) E E) (N : Real), LE.le (0 : Real) N → (∀ (x : E), Membership.mem S x → LE.le (Norm.norm (A (G x))) N) → (∀ (x : E), Membership.mem S x → ∀ (y : E), Membership.mem S y → LE.le (Norm.norm (HSub.hSub (A (G x)) (A (G y)))) (HMul.hMul N (HPow.hPow (Norm.norm (HSub.hSub (G x) (G y))) α))) → And (∀ (x : E), Membership.mem S x → LE.le (Norm.norm (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (fderiv Real P (G x)) (A (G x)))) (HMul.hMul C N)) (∀ (x : E), Membership.mem S x → ∀ (y : E), Membership.mem S y → LE.le (Norm.norm (HSub.hSub (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (fderiv Real P (G x)) (A (G x))) (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (fderiv Real P (G y)) (A (G y))))) (HMul.hMul (HMul.hMul C N) (HPow.hPow (Norm.norm (HSub.hSub x y)) α))))
public abbrev _RestrCutD_t75 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] {B : E → Real}, ContDiff Real (3 : WithTop ENat) B → ∀ {K : Set E}, IsCompact K → Convex Real K → Exists fun (C : Real) => And (LT.lt (0 : Real) C) (∀ (x : E), Membership.mem K x → ∀ (y : E), Membership.mem K y → LE.le (Norm.norm (HSub.hSub (fderiv Real (gradient B) x) (fderiv Real (gradient B) y))) (HMul.hMul C (Norm.norm (HSub.hSub x y))))
public abbrev _RestrCutD_t76 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {K : Set E}, Set.Nonempty K → IsComplete K → Convex Real K → ∀ {α : Real}, LE.le (0 : Real) α → ∀ (f : OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem K) F α), Exists fun (g : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) => And (∀ (x : Set.Elem K), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value g) (Subtype.val x)) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x)) (LE.le (Norm.norm g) (Norm.norm f))
public abbrev _RestrCutD_t77 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {K : Set E}, Set.Nonempty K → IsComplete K → Convex Real K → ∀ {α M : Real}, LE.le (0 : Real) α → LE.le (0 : Real) M → ∀ (f : Set.Elem K → F), Continuous f → (∀ (x : Set.Elem K), LE.le (Norm.norm (f x)) M) → (∀ (x y : Set.Elem K), LE.le (Norm.norm (HSub.hSub (f x) (f y))) (HMul.hMul M (HPow.hPow (Dist.dist x y) α))) → Exists fun (g : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) => And (∀ (x : Set.Elem K), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value g) (Subtype.val x)) (f x)) (LE.le (Norm.norm g) M)
public abbrev _RestrCutD_t78 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] (G P : E → E), ContDiff Real (3 : WithTop ENat) G → ContDiff Real (2 : WithTop ENat) P → ∀ {S : Set E}, IsCompact S → Convex Real S → (∀ (x : E), Membership.mem S x → ∀ (y : E), Membership.mem S y → LE.le (Norm.norm (HSub.hSub x y)) (1 : Real)) → ∀ {α : Real}, LE.le (0 : Real) α → LE.le α (1 : Real) → Exists fun (C : Real) => And (LT.lt (0 : Real) C) (∀ (A : E → ContinuousLinearMap (RingHom.id Real) E E) (N : Real), LE.le (0 : Real) N → (∀ (x : E), Membership.mem S x → LE.le (Norm.norm (A (G x))) N) → (∀ (x : E), Membership.mem S x → ∀ (y : E), Membership.mem S y → LE.le (Norm.norm (HSub.hSub (A (G x)) (A (G y)))) (HMul.hMul N (HPow.hPow (Norm.norm (HSub.hSub (G x) (G y))) α))) → And (∀ (x : E), Membership.mem S x → LE.le (Norm.norm (OAI.Analysis.PDE.Elliptic.inverseChartDrift A G P x)) (HMul.hMul C N)) (∀ (x : E), Membership.mem S x → ∀ (y : E), Membership.mem S y → LE.le (Norm.norm (HSub.hSub (OAI.Analysis.PDE.Elliptic.inverseChartDrift A G P x) (OAI.Analysis.PDE.Elliptic.inverseChartDrift A G P y))) (HMul.hMul (HMul.hMul C N) (HPow.hPow (Norm.norm (HSub.hSub x y)) α))))
public abbrev _RestrCutD_t79 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] {G P : E → E} {B : E → Real}, ContDiff Real (3 : WithTop ENat) G → ContDiff Real (3 : WithTop ENat) P → ContDiff Real (3 : WithTop ENat) B → ∀ {K : Set E}, IsCompact K → Exists fun (C : Real) => And (LT.lt (0 : Real) C) (∀ (e : E), LE.le (Norm.norm e) (1 : Real) → ∀ (x : E), Membership.mem K x → And (LE.le (Norm.norm (OAI.Analysis.PDE.Elliptic.chartTangentField G P e x)) C) (And (LE.le (Norm.norm (fderiv Real (OAI.Analysis.PDE.Elliptic.chartTangentField G P e) x)) C) (And (LE.le (Norm.norm (iteratedFDeriv Real (2 : Nat) (OAI.Analysis.PDE.Elliptic.chartTangentField G P e) x)) C) (And (LE.le (Norm.norm (fderiv Real (OAI.Analysis.PDE.Elliptic.fieldDerivative B (OAI.Analysis.PDE.Elliptic.chartTangentField G P e)) x)) C) (LE.le (Norm.norm (fderiv Real (gradient (OAI.Analysis.PDE.Elliptic.fieldDerivative B (OAI.Analysis.PDE.Elliptic.chartTangentField G P e))) x)) C)))))
public abbrev _RestrCutD_t80 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] {u : E → Real} {v z : E} {h κ A B a b : Real}, Eq (Norm.norm v) (1 : Real) → Eq (Inner.inner Real v z) (0 : Real) → LT.lt (0 : Real) h → LE.le h (1 : Real) → LT.lt (0 : Real) κ → LE.le κ (1 : Real) → LE.le (0 : Real) A → LE.le (0 : Real) B → LT.lt (0 : Real) a → LT.lt (0 : Real) b → DifferentiableAt Real u z → Filter.Eventually (fun (y : E) => Eq (Inner.inner Real v y) (0 : Real) → Eq (u y) (0 : Real)) (nhds z) → (∀ (y : E), Membership.mem (Metric.closedBall (HAdd.hAdd z (HSMul.hSMul h v)) (HDiv.hDiv (HMul.hMul κ h) (2 : Real))) y → DifferentiableAt Real u y) → (∀ (y : E), LE.le (Norm.norm (HSub.hSub y z)) (HMul.hMul (2 : Real) h) → LE.le (0 : Real) (Inner.inner Real v y) → LE.le (abs (HSub.hSub (u y) (HMul.hMul (DFunLike.coe (fderiv Real u z) v) (Inner.inner Real v y)))) (HMul.hMul (HMul.hMul A (HPow.hPow h a)) (Inner.inner Real v y))) → (∀ (y : E), Membership.mem (Metric.closedBall (HAdd.hAdd z (HSMul.hSMul h v)) (HDiv.hDiv (HMul.hMul κ h) (2 : Real))) y → LE.le (Norm.norm (HSub.hSub (fderiv Real u y) (fderiv Real u (HAdd.hAdd z (HSMul.hSMul h v))))) (HMul.hMul B (HPow.hPow (HDiv.hDiv (Norm.norm (HSub.hSub y (HAdd.hAdd z (HSMul.hSMul h v)))) h) b))) → LE.le (Norm.norm (HSub.hSub (fderiv Real u (HAdd.hAdd z (HSMul.hSMul h v))) (fderiv Real u z))) (HMul.hMul (HAdd.hAdd (HDiv.hDiv (HMul.hMul (8 : Real) A) (HPow.hPow κ (HAdd.hAdd (1 : Real) a))) B) (HPow.hPow h (HDiv.hDiv (HMul.hMul a b) (HAdd.hAdd (1 : Real) b))))
public abbrev _RestrCutD_t81 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] {f g : E → Real}, Differentiable Real f → Differentiable Real g → ∀ (T : E → E), Eq (OAI.Analysis.PDE.Elliptic.fieldDerivative (fun (x : E) => HSub.hSub (f x) (g x)) T) fun (x : E) => HSub.hSub (OAI.Analysis.PDE.Elliptic.fieldDerivative f T x) (OAI.Analysis.PDE.Elliptic.fieldDerivative g T x)
public abbrev _RestrCutD_t82 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] {ψ B : E → Real} {T : E → E}, ContDiff Real (3 : WithTop ENat) ψ → ContDiff Real (3 : WithTop ENat) B → ContDiff Real (2 : WithTop ENat) T → ∀ (x : E), LE.le (Norm.norm (fderiv Real (OAI.Analysis.PDE.Elliptic.fieldDerivative (fun (y : E) => HSub.hSub (ψ y) (B y)) T) x)) (HAdd.hAdd (HAdd.hAdd (HMul.hMul (Norm.norm (fderiv Real ψ x)) (Norm.norm (fderiv Real T x))) (HMul.hMul (Norm.norm (fderiv Real (gradient ψ) x)) (Norm.norm (T x)))) (Norm.norm (fderiv Real (OAI.Analysis.PDE.Elliptic.fieldDerivative B T) x)))
public abbrev _RestrCutD_t83 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] {u : E → Real}, Differentiable Real u → ∀ {v z e : E}, Eq (Norm.norm v) (1 : Real) → LT.lt (Norm.norm z) (1 : Real) → Eq (Inner.inner Real v z) (0 : Real) → Eq (Inner.inner Real v e) (0 : Real) → (∀ (y : E), LE.le (Norm.norm y) (1 : Real) → Eq (Inner.inner Real v y) (0 : Real) → Eq (u y) (0 : Real)) → Eq (DFunLike.coe (fderiv Real u z) e) (0 : Real)
public abbrev _RestrCutD_t84 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] {u : E → Real} {z : E}, DifferentiableAt Real u z → ∀ {v e : E}, Eq (Norm.norm v) (1 : Real) → Eq (Inner.inner Real v z) (0 : Real) → Eq (Inner.inner Real v e) (0 : Real) → Filter.Eventually (fun (y : E) => Eq (Inner.inner Real v y) (0 : Real) → Eq (u y) (0 : Real)) (nhds z) → Eq (DFunLike.coe (fderiv Real u z) e) (0 : Real)
public abbrev _RestrCutD_t85 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] (Q H : ContinuousLinearMap (RingHom.id Real) E E), LE.le (Norm.norm (OAI.Analysis.PDE.Elliptic.hessianCongruence Q H)) (HMul.hMul (HPow.hPow (Norm.norm Q) (2 : Nat)) (Norm.norm H))
public abbrev _RestrCutD_t86 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] (Q H K : ContinuousLinearMap (RingHom.id Real) E E), Eq (OAI.Analysis.PDE.Elliptic.hessianCongruence Q (HSub.hSub H K)) (HSub.hSub (OAI.Analysis.PDE.Elliptic.hessianCongruence Q H) (OAI.Analysis.PDE.Elliptic.hessianCongruence Q K))
public abbrev _RestrCutD_t87 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] (J K A : ContinuousLinearMap (RingHom.id Real) E E), LE.le (Norm.norm (HSub.hSub (OAI.Analysis.PDE.Elliptic.hessianCongruence J A) (OAI.Analysis.PDE.Elliptic.hessianCongruence K A))) (HAdd.hAdd (HMul.hMul (HMul.hMul (Norm.norm (HSub.hSub J K)) (Norm.norm A)) (Norm.norm J)) (HMul.hMul (HMul.hMul (Norm.norm K) (Norm.norm A)) (Norm.norm (HSub.hSub J K))))
public abbrev _RestrCutD_t88 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] {u B : E → Real}, ContDiff Real (2 : WithTop ENat) u → ContDiff Real (2 : WithTop ENat) B → ∀ (x : E), Eq (fderiv Real (gradient fun (y : E) => HSub.hSub (u y) (B y)) x) (HSub.hSub (fderiv Real (gradient u) x) (fderiv Real (gradient B) x))
public abbrev _RestrCutD_t89 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {u : E → Real} {T : E → E}, ContDiff Real (3 : WithTop ENat) u → ContDiff Real (2 : WithTop ENat) T → ∀ (v w x : E), Eq (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real (OAI.Analysis.PDE.Elliptic.fieldDerivative u T)) x) v) w) (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (DFunLike.coe (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real (fderiv Real u)) x) v) w) (T x)) (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real u) x) v) (DFunLike.coe (fderiv Real T x) w))) (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real u) x) w) (DFunLike.coe (fderiv Real T x) v))) (DFunLike.coe (fderiv Real u x) (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real T) x) v) w)))
public abbrev _RestrCutD_t90 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (ell : ContinuousLinearMap (RingHom.id Real) E Real) (v : E) {M : Real}, (∀ (e : E), LE.le (Norm.norm e) (1 : Real) → Eq (Inner.inner Real v e) (0 : Real) → LE.le (abs (DFunLike.coe ell e)) M) → ∀ (e : E), Eq (Inner.inner Real v e) (0 : Real) → LE.le (abs (DFunLike.coe ell e)) (HMul.hMul M (Norm.norm e))
public abbrev _RestrCutD_t91 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] {f : E → Real} {G : E → E} {S : Set E} {V W : Real}, Convex Real S → (∀ (z : E), Membership.mem S z → DifferentiableAt Real f (G z)) → (∀ (z : E), Membership.mem S z → DifferentiableAt Real G z) → (∀ (z : E), Membership.mem S z → Ne (f (G z)) (0 : Real)) → LE.le (0 : Real) V → LE.le (0 : Real) W → (∀ (z : E), Membership.mem S z → LE.le (HDiv.hDiv (Norm.norm (fderiv Real f (G z))) (abs (f (G z)))) V) → (∀ (z : E), Membership.mem S z → LE.le (Norm.norm (fderiv Real G z)) W) → ∀ {z z' : E}, Membership.mem S z → Membership.mem S z' → LE.le (abs (HSub.hSub (Real.log (f (G z))) (Real.log (f (G z'))))) (HMul.hMul (HMul.hMul V W) (Norm.norm (HSub.hSub z z')))
public abbrev _RestrCutD_t92 : Prop := ∀ {n : ℕ} [Nonempty (Fin n)] {lam L mu V : ℝ} (hlam : 0 < lam) (hL : 0 < L) (hmu : 0 < mu) (hV : 0 < V) (P G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hB : ContDiff ℝ 3 B), ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧ ∀ (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), ‖v‖ = 1 → (∀ z ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v, (fun y => P (G y)) =ᶠ[𝓝 z] id) → (∀ z ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v, ‖fderiv ℝ P (G z)‖ ≤ V) → (∀ z ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v, ‖fderiv ℝ G z‖ ≤ V) → (∀ z ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V) → (∀ z ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V) → ∀ (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ), ContDiff ℝ 3 u → Continuous f → (∀ z ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v, ‖fderiv ℝ u (G z)‖ ≤ V) → (∀ z ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V) → (∀ z ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))).PosDef) → (∀ z ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v, ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))‖ ≤ V) → (∀ z ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v, ‖OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (fderiv ℝ P (G z)) (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)))‖ ≤ V) → (∀ z ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v, ∀ w, mu * ‖w‖ ^ 2 ≤ inner ℝ w (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)) w)) → (∀ z ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (fderiv ℝ P (G z)) (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))) w)) → (∀ z ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v, ∀ w, inner ℝ w (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (fderiv ℝ P (G z)) (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))) w) ≤ L * ‖w‖ ^ 2) → (∀ z ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v, DifferentiableAt ℝ f (G z)) → (∀ z ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v, f (G z) ≠ 0) → (∀ z ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v, ‖fderiv ℝ f (G z)‖ / |f (G z)| ≤ V) → (∀ z ∈ OAI.Analysis.PDE.Elliptic.openHalfBall v, (fun y => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 (G z)] f) → (∀ z, ‖z‖ ≤ 2 → inner ℝ v z = 0 → u (G z) = B (G z)) → ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 → ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ ≤ C * ‖z - z'‖ ^ α
public abbrev _RestrCutD_t93 : Prop := ∀ {n : Nat} {ψ B f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {T : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)}, ContDiff Real (3 : WithTop ENat) ψ → ContDiff Real (3 : WithTop ENat) B → ContDiff Real (2 : WithTop ENat) T → ∀ {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)}, DifferentiableAt Real f x → Filter.EventuallyEq (nhds x) (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) f → LE.le (abs (OAI.Analysis.PDE.Elliptic.ellipticTrace (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) (OAI.Analysis.PDE.Elliptic.fieldDerivative (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HSub.hSub (ψ y) (B y)) T) x)) (HAdd.hAdd (HDiv.hDiv (HMul.hMul (Norm.norm (fderiv Real f x)) (Norm.norm (T x))) (abs (f x))) (HMul.hMul (HMul.hMul (Nat.cast (Module.finrank Real (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)))) (Norm.norm (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)))) (HAdd.hAdd (HAdd.hAdd (HMul.hMul (HMul.hMul (2 : Real) (Norm.norm (fderiv Real (gradient ψ) x))) (Norm.norm (fderiv Real T x))) (HMul.hMul (Norm.norm (fderiv Real ψ x)) (Norm.norm (iteratedFDeriv Real (2 : Nat) T x)))) (Norm.norm (fderiv Real (gradient (OAI.Analysis.PDE.Elliptic.fieldDerivative B T)) x)))))
public abbrev _RestrCutD_t94 : Prop := ∀ {n : Nat} {f g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiff Real (2 : WithTop ENat) f → ContDiff Real (2 : WithTop ENat) g → ∀ (x y v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Q J H : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat))) {t lam N C Err Rem F : Real}, LT.lt (0 : Real) lam → LE.le (0 : Real) N → LT.lt (0 : Real) C → Eq (Norm.norm v) (1 : Real) → Eq (ContinuousLinearMap.comp Q J) (ContinuousLinearMap.id Real (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat))) → LE.le (Norm.norm Q) C → LE.le (Norm.norm J) C → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)) → (∀ (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (HMul.hMul lam (HPow.hPow (Norm.norm w) (2 : Nat))) (Inner.inner Real w (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) w))) → (∀ (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (HMul.hMul lam (HPow.hPow (Norm.norm w) (2 : Nat))) (Inner.inner Real w (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)) w))) → LE.le (Norm.norm (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))) N → LE.le (Norm.norm (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y))) N → LE.le (Norm.norm (HSub.hSub (HSub.hSub (fderiv Real (gradient g) y) (fderiv Real (gradient f) x)) (OAI.Analysis.PDE.Elliptic.hessianCongruence Q H))) Err → LE.le (Norm.norm (HSub.hSub H (HSMul.hSMul t (DFunLike.coe (DFunLike.coe (InnerProductSpace.rankOne Real) v) v)))) Rem → LE.le (abs (HSub.hSub (Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y))) (Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))))) F → LE.le (Norm.norm (HSub.hSub (fderiv Real (gradient g) y) (fderiv Real (gradient f) x))) (HAdd.hAdd (HMul.hMul (HPow.hPow C (2 : Nat)) (HDiv.hDiv (HAdd.hAdd F (HMul.hMul (HMul.hMul (Nat.cast (Module.finrank Real (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)))) N) (HAdd.hAdd Err (HMul.hMul (HPow.hPow C (2 : Nat)) Rem)))) (HDiv.hDiv lam (HPow.hPow C (2 : Nat))))) (HAdd.hAdd Err (HMul.hMul (HPow.hPow C (2 : Nat)) Rem)))
public abbrev _RestrCutD_t95 : Prop := ∀ {n : Nat} {u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)}, ContDiff Real (2 : WithTop ENat) u → Continuous f → Continuous G → ∀ {v z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)}, Eq (Norm.norm v) (1 : Real) → LT.lt (Norm.norm z) (1 : Real) → Eq (Inner.inner Real v z) (0 : Real) → (∀ (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (OAI.Analysis.PDE.Elliptic.openHalfBall v) y → Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G y))) (f (G y))) → Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))) (f (G z))
public abbrev _RestrCutD_t96 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] {f : E → Real}, ContDiff Real (2 : WithTop ENat) f → ∀ (x : E), Eq (Norm.norm (fderiv Real (gradient f) x)) (Norm.norm (fderiv Real (fderiv Real f) x))
public abbrev _RestrCutD_t97 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] {f : E → Real}, ContDiff Real (2 : WithTop ENat) f → ∀ (x y : E), Eq (Norm.norm (HSub.hSub (fderiv Real (gradient f) x) (fderiv Real (gradient f) y))) (Norm.norm (HSub.hSub (fderiv Real (fderiv Real f) x) (fderiv Real (fderiv Real f) y)))
public abbrev _RestrCutD_t98 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] (H : ContinuousLinearMap (RingHom.id Real) E E) {ν : E}, Eq (Norm.norm ν) (1 : Real) → LinearMap.IsSymmetric (ContinuousLinearMap.toLinearMap H) → ∀ {T M : Real}, LE.le (0 : Real) T → LE.le (0 : Real) M → (∀ (v w : E), Eq (Inner.inner Real ν v) (0 : Real) → Eq (Inner.inner Real ν w) (0 : Real) → LE.le (abs (Inner.inner Real (DFunLike.coe H v) w)) (HMul.hMul (HMul.hMul T (Norm.norm v)) (Norm.norm w))) → (∀ (v : E), Eq (Inner.inner Real ν v) (0 : Real) → LE.le (abs (Inner.inner Real (DFunLike.coe H ν) v)) (HMul.hMul M (Norm.norm v))) → LE.le (Norm.norm (HSub.hSub H (HSMul.hSMul (Inner.inner Real (DFunLike.coe H ν) ν) (DFunLike.coe (DFunLike.coe (InnerProductSpace.rankOne Real) ν) ν)))) (HAdd.hAdd (HMul.hMul (4 : Real) T) (HMul.hMul (4 : Real) M))
public abbrev _RestrCutD_t99 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] (T A : ContinuousLinearMap (RingHom.id Real) E E), LE.le (Norm.norm (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator T A)) (HMul.hMul (HPow.hPow (Norm.norm T) (2 : Nat)) (Norm.norm A))
public abbrev _RestrCutD_t100 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] (J K A B : ContinuousLinearMap (RingHom.id Real) E E), LE.le (Norm.norm (HSub.hSub (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A) (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator K B))) (HAdd.hAdd (HAdd.hAdd (HMul.hMul (HPow.hPow (Norm.norm J) (2 : Nat)) (Norm.norm (HSub.hSub A B))) (HMul.hMul (HMul.hMul (Norm.norm (HSub.hSub J K)) (Norm.norm B)) (Norm.norm J))) (HMul.hMul (HMul.hMul (Norm.norm K) (Norm.norm B)) (Norm.norm (HSub.hSub J K))))
public abbrev _RestrCutD_t101 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {g : E → F} (x : E), LE.le (Norm.norm (fderiv Real (fderiv Real g) x)) (Norm.norm (iteratedFDeriv Real (2 : Nat) g x))
public abbrev _RestrCutD_t102 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] {G : E → E} (z : E), LE.le (Norm.norm (fderiv Real (fderiv Real (fderiv Real G)) z)) (Norm.norm (iteratedFDeriv Real (3 : Nat) G z))
public abbrev _RestrCutD_t103 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (w : E → Real) (x₀ : E) {r : Real}, LT.lt (0 : Real) r → (ContDiff Real (2 : WithTop ENat) fun (y : E) => HMul.hMul (OAI.Analysis.PDE.Schauder.radialCutoff (1 / 4 : Real) y) (w (HAdd.hAdd x₀ (HSMul.hSMul r y)))) → ContDiffAt Real (2 : WithTop ENat) w x₀
public abbrev _RestrCutD_t104 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] (w : E → Real) (x₀ : E) (L : ContinuousLinearEquiv (RingHom.id Real) E E), ContDiffAt Real (2 : WithTop ENat) (fun (y : E) => w (HAdd.hAdd x₀ (DFunLike.coe L y))) (0 : E) → ContDiffAt Real (2 : WithTop ENat) w x₀
public abbrev _RestrCutD_t105 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [FiniteDimensional Real E] [HasContDiffBump E] [inst_4 : NormedAddCommGroup F] [inst_5 : NormedSpace Real F] (f : E → F) (x₀ : E), ContDiffAt Real (1 : WithTop ENat) f x₀ → ∀ {α : Real}, LE.le (0 : Real) α → LE.le α (1 : Real) → Exists fun (H : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) => Filter.EventuallyEq (nhds x₀) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value H)) f
public abbrev _RestrCutD_t106 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [FiniteDimensional Real E] [ProperSpace E] [HasContDiffBump E] (u : E → Real) (x₀ : E), ContDiffAt Real (2 : WithTop ENat) u x₀ → ∀ {R α C : Real}, LT.lt (0 : Real) R → LE.le (0 : Real) α → LE.le α (1 : Real) → LE.le (0 : Real) C → (∀ (x : E), Membership.mem (Metric.ball x₀ R) x → ∀ (y : E), Membership.mem (Metric.ball x₀ R) y → LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real u) x) (fderiv Real (fderiv Real u) y))) (HMul.hMul C (HPow.hPow (Norm.norm (HSub.hSub x y)) α))) → Exists fun (g : E → Real) => And (ContDiff Real (2 : WithTop ENat) g) (And (HasCompactSupport g) (And (Filter.EventuallyEq (nhds x₀) g u) (Exists fun (V : OAI.Analysis.Normed.Function.Holder.HolderMap E (ContinuousLinearMap (RingHom.id Real) E Real) α) => Exists fun (H : OAI.Analysis.Normed.Function.Holder.HolderMap E (ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E Real)) α) => And (∀ (x : E), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value V) x) (fderiv Real g x)) (∀ (x : E), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value H) x) (fderiv Real (fderiv Real g) x)))))
public abbrev _RestrCutD_t107 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] (u : E → Real), Differentiable Real u → ∀ (x₀ x : E) (r : Real), Eq (fderiv Real (fun (y : E) => u (HAdd.hAdd x₀ (HSMul.hSMul r y))) x) (HSMul.hSMul r (fderiv Real u (HAdd.hAdd x₀ (HSMul.hSMul r x))))
public abbrev _RestrCutD_t108 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] (u : E → Real), Differentiable Real u → ∀ (x₀ x : E) (L : ContinuousLinearMap (RingHom.id Real) E E), Eq (fderiv Real (fun (y : E) => u (HAdd.hAdd x₀ (DFunLike.coe L y))) x) (ContinuousLinearMap.comp (fderiv Real u (HAdd.hAdd x₀ (DFunLike.coe L x))) L)
public abbrev _RestrCutD_t109 : Prop := ∀ {I : Type 0} [inst : Fintype I] [inst_1 : DecidableEq I] {m : Nat} (e : Equiv I (Fin m)), LE.le (3 : Nat) m → ∀ {α : Real}, LT.lt (0 : Real) α → LT.lt α (1 : Real) → ∀ (A : EuclideanSpace Real I → Matrix I I Real) (u f : EuclideanSpace Real I → Real) (x₀ : EuclideanSpace Real I), ContDiffAt Real (1 : WithTop ENat) A x₀ → ContDiff Real (2 : WithTop ENat) u → ContDiffAt Real (1 : WithTop ENat) f x₀ → Filter.Eventually (fun (x : EuclideanSpace Real I) => Matrix.PosDef (A x)) (nhds x₀) → Filter.Eventually (fun (x : EuclideanSpace Real I) => Eq (OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator A u x) (f x)) (nhds x₀) → Exists fun (r : Real) => And (GT.gt r (0 : Real)) (Exists fun (C : Real) => And (GT.gt C (0 : Real)) (∀ (x : EuclideanSpace Real I), Membership.mem (Metric.ball x₀ r) x → ∀ (y : EuclideanSpace Real I), Membership.mem (Metric.ball x₀ r) y → LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real u) x) (fderiv Real (fderiv Real u) y))) (HMul.hMul C (HPow.hPow (Norm.norm (HSub.hSub x y)) α))))
public abbrev _RestrCutD_t110 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {α : Real} (hα : LE.le (0 : Real) α) (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ : E) (r : Real), LE.le (Norm.norm (OAI.Analysis.PDE.Schauder.holderAffinePullback hα f x₀ r)) (HMul.hMul (HAdd.hAdd (1 : Real) (HPow.hPow (abs r) α)) (Norm.norm f))
public abbrev _RestrCutD_t111 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {α : Real} (hα : LE.le (0 : Real) α) (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ : E) (L : ContinuousLinearMap (RingHom.id Real) E E), LE.le (Norm.norm (OAI.Analysis.PDE.Schauder.holderLinearAffinePullback hα f x₀ L)) (HMul.hMul (HAdd.hAdd (1 : Real) (HPow.hPow (Norm.norm L) α)) (Norm.norm f))
public abbrev _RestrCutD_t112 : Prop := ∀ {m : Nat} {α : Real} {A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) (Matrix (Fin m) (Fin m) Real) α} {x₀ : EuclideanSpace Real (Fin m)} {k : Fin m} {r P ell Λ : Real} (self : OAI.Analysis.PDE.Schauder.BoundaryFrozenData A x₀ k r P ell Λ), LT.lt (0 : Real) (OAI.Analysis.PDE.Schauder.BoundaryFrozenData.c self)
public abbrev _RestrCutD_t113 : Prop := ∀ {m : Nat} {α : Real} {A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) (Matrix (Fin m) (Fin m) Real) α} {x₀ : EuclideanSpace Real (Fin m)} {k : Fin m} {r P ell Λ : Real} (self : OAI.Analysis.PDE.Schauder.BoundaryFrozenData A x₀ k r P ell Λ) (u : EuclideanSpace Real (Fin m) → Real), ContDiff Real (2 : WithTop ENat) u → ∀ (x : EuclideanSpace Real (Fin m)), LE.le (Norm.norm x) (1 : Real) → Eq (OAI.Analysis.PDE.Schauder.nondivergenceOperator (fun (y : EuclideanSpace Real (Fin m)) => HSub.hSub (1 : Matrix (Fin m) (Fin m) Real) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Schauder.BoundaryFrozenData.B self)) y)) (fun (y : EuclideanSpace Real (Fin m)) => u (HAdd.hAdd x₀ (DFunLike.coe (OAI.Analysis.PDE.Schauder.BoundaryFrozenData.L self) (HSMul.hSMul r y)))) x) (HMul.hMul (HPow.hPow r (2 : Nat)) (OAI.Analysis.PDE.Schauder.nondivergenceOperator (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value A)) u (HAdd.hAdd x₀ (DFunLike.coe (OAI.Analysis.PDE.Schauder.BoundaryFrozenData.L self) (HSMul.hSMul r x)))))
public abbrev _RestrCutD_t114 : Prop := ∀ {m : Nat} {α : Real} {A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) (Matrix (Fin m) (Fin m) Real) α} {x₀ : EuclideanSpace Real (Fin m)} {k : Fin m} {r P ell Λ : Real} (self : OAI.Analysis.PDE.Schauder.BoundaryFrozenData A x₀ k r P ell Λ), LE.le (Norm.norm (OAI.Analysis.PDE.Schauder.BoundaryFrozenData.B self)) (1 : Real)
public abbrev _RestrCutD_t115 : Prop := ∀ {m : Nat} {α : Real} {A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) (Matrix (Fin m) (Fin m) Real) α} {x₀ : EuclideanSpace Real (Fin m)} {k : Fin m} {r P ell Λ : Real} (self : OAI.Analysis.PDE.Schauder.BoundaryFrozenData A x₀ k r P ell Λ), LE.le (Norm.norm (ContinuousLinearEquiv.toContinuousLinearMap (OAI.Analysis.PDE.Schauder.BoundaryFrozenData.L self))) (Real.sqrt Λ)
public abbrev _RestrCutD_t116 : Prop := ∀ {m : Nat} {α : Real} {A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) (Matrix (Fin m) (Fin m) Real) α} {x₀ : EuclideanSpace Real (Fin m)} {k : Fin m} {r P ell Λ : Real} (self : OAI.Analysis.PDE.Schauder.BoundaryFrozenData A x₀ k r P ell Λ), LE.le (Norm.norm (ContinuousLinearEquiv.toContinuousLinearMap (ContinuousLinearEquiv.symm (OAI.Analysis.PDE.Schauder.BoundaryFrozenData.L self)))) (Inv.inv (Real.sqrt ell))
public abbrev _RestrCutD_t117 : Prop := ∀ {m : Nat} {α : Real} {A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) (Matrix (Fin m) (Fin m) Real) α} {x₀ : EuclideanSpace Real (Fin m)} {k : Fin m} {r P ell Λ : Real} (self : OAI.Analysis.PDE.Schauder.BoundaryFrozenData A x₀ k r P ell Λ) (x : EuclideanSpace Real (Fin m)), Eq (WithLp.ofLp (DFunLike.coe (OAI.Analysis.PDE.Schauder.BoundaryFrozenData.L self) x) k) (HMul.hMul (OAI.Analysis.PDE.Schauder.BoundaryFrozenData.c self) (WithLp.ofLp x k))
public abbrev _RestrCutD_t118 : Prop := ∀ {m : Nat} {α : Real} {A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) (Matrix (Fin m) (Fin m) Real) α} {x₀ : EuclideanSpace Real (Fin m)} {k : Fin m} {r P ell Λ : Real} (self : OAI.Analysis.PDE.Schauder.BoundaryFrozenData A x₀ k r P ell Λ), LE.le (HMul.hMul (HMul.hMul (HMul.hMul (HMul.hMul P (Nat.cast m)) (Nat.cast m)) (Norm.norm (OAI.Analysis.PDE.Schauder.BoundaryFrozenData.B self))) (HAdd.hAdd (1 : Real) (HPow.hPow (3 : Real) α))) (1 / 2 : Real)
public abbrev _RestrCutD_t119 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {α : Real} (hα : LE.le (0 : Real) α) (b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α) (u : E → Real), Differentiable Real u → ∀ (x₀ : E) (T : ContinuousLinearEquiv (RingHom.id Real) E E) (c : Real) (x : E), Eq (DFunLike.coe (fderiv Real (fun (y : E) => u (HAdd.hAdd x₀ (DFunLike.coe T y))) x) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Schauder.affineDriftHolder hα b x₀ T c)) x)) (HMul.hMul c (DFunLike.coe (fderiv Real u (HAdd.hAdd x₀ (DFunLike.coe T x))) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value b) (HAdd.hAdd x₀ (DFunLike.coe T x)))))
public abbrev _RestrCutD_t120 : Prop := ∀ {m : Nat} (k : Fin m) {α J ε : Real}, LT.lt (0 : Real) α → LE.le α (1 : Real) → LE.le (0 : Real) J → LT.lt (0 : Real) ε → Exists fun (D : Real) => And (GT.gt D (0 : Real)) (∀ (L : ContinuousLinearEquiv (RingHom.id Real) (EuclideanSpace Real (Fin m)) (EuclideanSpace Real (Fin m))), LE.le (Norm.norm (ContinuousLinearEquiv.toContinuousLinearMap (ContinuousLinearEquiv.symm L))) J → ∀ (c : Real), LT.lt (0 : Real) c → (∀ (z : EuclideanSpace Real (Fin m)), Eq (WithLp.ofLp (DFunLike.coe L z) k) (HMul.hMul c (WithLp.ofLp z k))) → ∀ (x₀ : EuclideanSpace Real (Fin m)), Eq (WithLp.ofLp x₀ k) (0 : (fun (x : Fin m) => Real) k) → ∀ (u : EuclideanSpace Real (Fin m) → Real), ContDiff Real (2 : WithTop ENat) u → ∀ (H M : Real), LE.le (0 : Real) H → LE.le (0 : Real) M → (∀ (z : EuclideanSpace Real (Fin m)), LE.le (0 : (fun (x : Fin m) => Real) k) (WithLp.ofLp z k) → LE.le (abs (HMul.hMul (OAI.Analysis.PDE.Schauder.radialCutoff (1 / 2 : Real) z) (u (HAdd.hAdd x₀ (DFunLike.coe L z))))) M) → (∀ (x : EuclideanSpace Real (Fin m)), LE.le (0 : (fun (x : Fin m) => Real) k) (WithLp.ofLp x k) → ∀ (y : EuclideanSpace Real (Fin m)), LE.le (0 : (fun (x : Fin m) => Real) k) (WithLp.ofLp y k) → LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real fun (z : EuclideanSpace Real (Fin m)) => HMul.hMul (OAI.Analysis.PDE.Schauder.radialCutoff (1 / 2 : Real) z) (u (HAdd.hAdd x₀ (DFunLike.coe L z)))) x) (fderiv Real (fderiv Real fun (z : EuclideanSpace Real (Fin m)) => HMul.hMul (OAI.Analysis.PDE.Schauder.radialCutoff (1 / 2 : Real) z) (u (HAdd.hAdd x₀ (DFunLike.coe L z)))) y))) (HMul.hMul H (HPow.hPow (Norm.norm (HSub.hSub x y)) α))) → ∀ (x : EuclideanSpace Real (Fin m)), Membership.mem (Metric.ball x₀ (HDiv.hDiv (1 / 4 : Real) (HAdd.hAdd J (1 : Real)))) x → LE.le (0 : (fun (x : Fin m) => Real) k) (WithLp.ofLp x k) → And (LE.le (abs (u x)) M) (And (LE.le (Norm.norm (fderiv Real u x)) (HAdd.hAdd (HMul.hMul ε H) (HMul.hMul D M))) (LE.le (Norm.norm (fderiv Real (fderiv Real u) x)) (HAdd.hAdd (HMul.hMul ε H) (HMul.hMul D M)))))
public abbrev _RestrCutD_t121 : Prop := ∀ {m : Nat} {α : Real} (A : EuclideanSpace Real (Fin m) → ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) (EuclideanSpace Real (Fin m))) (G P : EuclideanSpace Real (Fin m) → EuclideanSpace Real (Fin m)) (u : EuclideanSpace Real (Fin m) → Real), ContDiff Real (2 : WithTop ENat) G → ContDiff Real (1 : WithTop ENat) P → ContDiff Real (2 : WithTop ENat) u → ∀ (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) (Matrix (Fin m) (Fin m) Real) α) (b : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) (EuclideanSpace Real (Fin m)) α) (x : EuclideanSpace Real (Fin m)), LinearMap.IsSymmetric (ContinuousLinearMap.toLinearMap (A (G x))) → Filter.EventuallyEq (nhds x) (fun (y : EuclideanSpace Real (Fin m)) => P (G y)) id → Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value B) x) (DFunLike.coe OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (fderiv Real P (G x)) (A (G x)))) → Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value b) x) (OAI.Analysis.PDE.Elliptic.inverseChartDrift A G P x) → Eq (OAI.Analysis.PDE.Schauder.nondivergenceOperator (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value B)) (fun (y : EuclideanSpace Real (Fin m)) => u (G y)) x) (HAdd.hAdd (OAI.Analysis.PDE.Elliptic.ellipticTrace A u (G x)) (DFunLike.coe (fderiv Real (fun (y : EuclideanSpace Real (Fin m)) => u (G y)) x) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value b) x)))
public abbrev _RestrCutD_t122 : Prop := ∀ {X : Type 0} {E : Type 0} [inst : MetricSpace X] [CompactSpace X] [inst_2 : NormedAddCommGroup E] (r : X → Real), (∀ (x : X), LT.lt (0 : Real) (r x)) → ∀ {α : Real}, LT.lt (0 : Real) α → Exists fun (C : Real) => And (GT.gt C (0 : Real)) (∀ (f : X → E) (M : Real), LE.le (0 : Real) M → (∀ (x y : X), LE.le (Dist.dist y x) (r x) → And (LE.le (Norm.norm (f y)) M) (∀ (z : X), LE.le (Dist.dist z x) (r x) → LE.le (Norm.norm (HSub.hSub (f y) (f z))) (HMul.hMul M (HPow.hPow (Dist.dist y z) α)))) → And (∀ (x : X), LE.le (Norm.norm (f x)) (HMul.hMul C M)) (∀ (x y : X), LE.le (Norm.norm (HSub.hSub (f x) (f y))) (HMul.hMul (HMul.hMul C M) (HPow.hPow (Dist.dist x y) α))))
public abbrev _RestrCutD_t123 : Prop := ∀ {X : Type 0} {F₀ : Type 0} {F₁ : Type 0} {F₂ : Type 0} {I : Type 0} [inst : MetricSpace X] [CompactSpace X] [inst_2 : NormedAddCommGroup F₀] [inst_3 : NormedAddCommGroup F₁] [inst_4 : NormedAddCommGroup F₂] (f₀ : I → X → F₀) (f₁ : I → X → F₁) (f₂ : I → X → F₂) (α : Real) (H N : I → Real), (∀ (i : I), LE.le (0 : Real) (N i)) → (∀ (x : X), Exists fun (r : Real) => And (GT.gt r (0 : Real)) (∀ (ε : Real), GT.gt ε (0 : Real) → Exists fun (D : Real) => And (GT.gt D (0 : Real)) (∀ (i : I), OAI.Analysis.PDE.Schauder.JetBoundOnBall (f₀ i) (f₁ i) (f₂ i) α x r (HAdd.hAdd (HMul.hMul ε (H i)) (HMul.hMul D (N i)))))) → Exists fun (r : X → Real) => And (∀ (x : X), LT.lt (0 : Real) (r x)) (∀ (ε : Real), GT.gt ε (0 : Real) → Exists fun (D : Real) => And (GT.gt D (0 : Real)) (∀ (i : I) (x : X), OAI.Analysis.PDE.Schauder.JetBoundOnBall (f₀ i) (f₁ i) (f₂ i) α x (r x) (HAdd.hAdd (HMul.hMul ε (H i)) (HMul.hMul D (N i)))))
public abbrev _RestrCutD_t124 : Prop := ∀ {m : Nat} {α : Real} (hα : LE.le (0 : Real) α) (hα1 : LE.le α (1 : Real)) (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) (Matrix (Fin m) (Fin m) Real) α) (χ u : EuclideanSpace Real (Fin m) → Real) (hχ : ContDiff Real (3 : WithTop ENat) χ) (hχc : HasCompactSupport χ), ContDiff Real (2 : WithTop ENat) u → ∀ (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) Real α) (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) Real) α), (∀ (x : EuclideanSpace Real (Fin m)), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value U) x) (u x)) → (∀ (x : EuclideanSpace Real (Fin m)), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value V) x) (fderiv Real u x)) → (∀ (x : EuclideanSpace Real (Fin m)), Membership.mem (Function.support χ) x → Eq (OAI.Analysis.PDE.Schauder.nondivergenceOperator (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value A)) u x) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value F) x)) → ∀ (x : EuclideanSpace Real (Fin m)), Eq (OAI.Analysis.PDE.Schauder.nondivergenceOperator (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value A)) (fun (y : EuclideanSpace Real (Fin m)) => HMul.hMul (χ y) (u y)) x) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Schauder.cutoffJetForcing hα hα1 A χ hχ hχc F U V)) x)
public abbrev _RestrCutD_t125 : Prop := ∀ {m : Nat} {α : Real} (hα : LE.le (0 : Real) α) (hα1 : LE.le α (1 : Real)) (χ : EuclideanSpace Real (Fin m) → Real) (hχ : ContDiff Real (3 : WithTop ENat) χ) (hχc : HasCompactSupport χ), Exists fun (C : Real) => And (GT.gt C (0 : Real)) (∀ (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) (Matrix (Fin m) (Fin m) Real) α) (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) Real α) (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) Real) α), LE.le (Norm.norm (OAI.Analysis.PDE.Schauder.cutoffJetForcing hα hα1 A χ hχ hχc F U V)) (HMul.hMul C (HAdd.hAdd (Norm.norm F) (HMul.hMul (Norm.norm A) (HAdd.hAdd (Norm.norm U) (Norm.norm V))))))
public abbrev _RestrCutD_t126 : Prop := ∀ {m : Nat} {α : Real} (hα : LE.le (0 : Real) α) (hα1 : LE.le α (1 : Real)) (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) (Matrix (Fin m) (Fin m) Real) α) (χ : EuclideanSpace Real (Fin m) → Real) (hχ : ContDiff Real (3 : WithTop ENat) χ) (hχc : HasCompactSupport χ) (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) Real α) (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) Real) α) (x : EuclideanSpace Real (Fin m)), Not (Membership.mem (tsupport χ) x) → Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Schauder.cutoffJetForcing hα hα1 A χ hχ hχc F U V)) x) (0 : Real)
public abbrev _RestrCutD_t127 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] {F : Type 0} [inst_2 : NormedAddCommGroup F] [inst_3 : InnerProductSpace Real F] (e : LinearIsometryEquiv (RingHom.id Real) E F) (u : F → Real), Differentiable Real u → ∀ (v : E), Eq (OAI.Analysis.PDE.Dirichlet.directionalDerivative (Function.comp u (DFunLike.coe e)) v) (Function.comp (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (DFunLike.coe e v)) (DFunLike.coe e))
public abbrev _RestrCutD_t128 : Prop := ∀ {m : Nat} (A : EuclideanSpace Real (Fin m) → ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) (EuclideanSpace Real (Fin m))) (u : EuclideanSpace Real (Fin m) → Real), ContDiff Real (2 : WithTop ENat) u → ∀ (x : EuclideanSpace Real (Fin m)), LinearMap.IsSymmetric (ContinuousLinearMap.toLinearMap (A x)) → Eq (OAI.Analysis.PDE.Elliptic.ellipticTrace A u x) (OAI.Analysis.PDE.Schauder.nondivergenceOperator (fun (y : EuclideanSpace Real (Fin m)) => DFunLike.coe OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (A y)) u x)
public abbrev _RestrCutD_t129 : Prop := ∀ {m : Nat} (A : ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) (EuclideanSpace Real (Fin m))), LinearMap.IsSymmetric (ContinuousLinearMap.toLinearMap A) → (∀ (x : EuclideanSpace Real (Fin m)), Ne x (0 : EuclideanSpace Real (Fin m)) → LT.lt (0 : Real) (Inner.inner Real (DFunLike.coe A x) x)) → Matrix.PosDef (DFunLike.coe OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix A)
public abbrev _RestrCutD_t130 : Prop := ∀ {n : Nat} {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat))} {hΩK : LE.le Ω K} {α R : Real}, LE.le (0 : Real) α → LE.le (0 : Real) R → Exists fun (N : Real) => And (GE.ge N (0 : Real)) (∀ (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real) (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := Real) hΩK α), LE.le (Norm.norm U) R → (∀ (x : Set.Elem K), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U) x) (fderiv Real (fderiv Real u) (Subtype.val x))) → And (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem K x → LE.le (Norm.norm (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x))) N) (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem K x → ∀ (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem K y → LE.le (Norm.norm (HSub.hSub (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)) (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)))) (HMul.hMul N (HPow.hPow (Dist.dist x y) α))))
public abbrev _RestrCutD_t131 : Prop := ∀ {m : Nat} (G P : EuclideanSpace Real (Fin m) → EuclideanSpace Real (Fin m)), ContDiff Real (3 : WithTop ENat) G → ContDiff Real (2 : WithTop ENat) P → ∀ {S : Set (EuclideanSpace Real (Fin m))}, Set.Nonempty S → IsCompact S → Convex Real S → (∀ (x : EuclideanSpace Real (Fin m)), Membership.mem S x → ∀ (y : EuclideanSpace Real (Fin m)), Membership.mem S y → LE.le (Norm.norm (HSub.hSub x y)) (1 : Real)) → ∀ {α : Real}, LE.le (0 : Real) α → LE.le α (1 : Real) → Exists fun (C : Real) => And (GT.gt C (0 : Real)) (∀ (A : EuclideanSpace Real (Fin m) → ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) (EuclideanSpace Real (Fin m))), Continuous A → ∀ (N : Real), LE.le (0 : Real) N → (∀ (x : EuclideanSpace Real (Fin m)), Membership.mem S x → LE.le (Norm.norm (A (G x))) N) → (∀ (x : EuclideanSpace Real (Fin m)), Membership.mem S x → ∀ (y : EuclideanSpace Real (Fin m)), Membership.mem S y → LE.le (Norm.norm (HSub.hSub (A (G x)) (A (G y)))) (HMul.hMul N (HPow.hPow (Norm.norm (HSub.hSub (G x) (G y))) α))) → Exists fun (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) (Matrix (Fin m) (Fin m) Real) α) => Exists fun (b : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) (EuclideanSpace Real (Fin m)) α) => And (LE.le (Norm.norm B) (HMul.hMul C N)) (And (LE.le (Norm.norm b) (HMul.hMul C N)) (And (∀ (x : EuclideanSpace Real (Fin m)), Membership.mem S x → Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value B) x) (DFunLike.coe OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (fderiv Real P (G x)) (A (G x))))) (∀ (x : EuclideanSpace Real (Fin m)), Membership.mem S x → Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value b) x) (OAI.Analysis.PDE.Elliptic.inverseChartDrift A G P x)))))
public abbrev _RestrCutD_t132 : Prop := ∀ {m : Nat} (A : Matrix (Fin m) (Fin m) Real), Matrix.PosDef A → Exists fun (L : ContinuousLinearEquiv (RingHom.id Real) (EuclideanSpace Real (Fin m)) (EuclideanSpace Real (Fin m))) => Exists fun (P : Matrix (Fin m) (Fin m) Real) => Exists fun (Q : Matrix (Fin m) (Fin m) Real) => And (Eq (Matrix.toEuclideanCLM (𝕜 := ℝ) P) (ContinuousLinearEquiv.toContinuousLinearMap L)) (And (Eq (Matrix.toEuclideanCLM (𝕜 := ℝ) Q) (ContinuousLinearEquiv.toContinuousLinearMap (ContinuousLinearEquiv.symm L))) (And (Eq (HMul.hMul P Q) (1 : Matrix (Fin m) (Fin m) Real)) (And (Eq (HMul.hMul Q P) (1 : Matrix (Fin m) (Fin m) Real)) (Eq (HMul.hMul (HMul.hMul Q A) (Matrix.transpose Q)) (1 : Matrix (Fin m) (Fin m) Real)))))
public abbrev _RestrCutD_t133 : Prop := ∀ {α K ε ρ : Real}, LT.lt (0 : Real) α → LE.le (0 : Real) K → LT.lt (0 : Real) ε → LT.lt (0 : Real) ρ → Exists fun (r : Real) => And (GT.gt r (0 : Real)) (And (LT.lt r ρ) (LT.lt (HMul.hMul K (HPow.hPow r α)) ε))
public abbrev _RestrCutD_t134 : Prop := ∀ {m : Nat} {α ell Λ N P ρ : Real}, LT.lt (0 : Real) α → LT.lt α (1 : Real) → LT.lt (0 : Real) ell → LE.le (0 : Real) Λ → LE.le (0 : Real) N → LE.le (0 : Real) P → LT.lt (0 : Real) ρ → Exists fun (r : Real) => And (GT.gt r (0 : Real)) (And (LT.lt r ρ) (∀ (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) (Matrix (Fin m) (Fin m) Real) α), LE.le (Norm.norm A) N → ∀ (x₀ : EuclideanSpace Real (Fin m)) (k : Fin m), Matrix.PosDef (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) x₀) → (∀ (x : EuclideanSpace Real (Fin m)), LE.le (HMul.hMul ell (HPow.hPow (Norm.norm x) (2 : Nat))) (Inner.inner Real x (DFunLike.coe (Matrix.toEuclideanCLM (𝕜 := ℝ) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) x₀)) x))) → (∀ (x : EuclideanSpace Real (Fin m)), LE.le (Inner.inner Real x (DFunLike.coe (Matrix.toEuclideanCLM (𝕜 := ℝ) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) x₀)) x)) (HMul.hMul Λ (HPow.hPow (Norm.norm x) (2 : Nat)))) → Nonempty (OAI.Analysis.PDE.Schauder.BoundaryFrozenData A x₀ k r P ell Λ)))
public abbrev _RestrCutD_t135 : Prop := ∀ {m : Nat} (k : Fin m) (u : EuclideanSpace Real (Fin m) → Real), ContDiff Real (2 : WithTop ENat) u → ∀ (L : ContinuousLinearEquiv (RingHom.id Real) (EuclideanSpace Real (Fin m)) (EuclideanSpace Real (Fin m))) (x₀ : EuclideanSpace Real (Fin m)), Eq (WithLp.ofLp x₀ k) (0 : (fun (x : Fin m) => Real) k) → ∀ {s α H N c : Real}, LT.lt (0 : Real) s → LE.le (0 : Real) α → LE.le (0 : Real) H → LE.le (0 : Real) N → LE.le (Norm.norm (ContinuousLinearEquiv.toContinuousLinearMap (ContinuousLinearEquiv.symm L))) N → LT.lt (0 : Real) c → (∀ (x : EuclideanSpace Real (Fin m)), Eq (WithLp.ofLp (DFunLike.coe L x) k) (HMul.hMul c (WithLp.ofLp x k))) → (∀ (x : EuclideanSpace Real (Fin m)), Membership.mem (Metric.ball (0 : EuclideanSpace Real (Fin m)) s) x → LE.le (0 : (fun (x : Fin m) => Real) k) (WithLp.ofLp x k) → ∀ (y : EuclideanSpace Real (Fin m)), Membership.mem (Metric.ball (0 : EuclideanSpace Real (Fin m)) s) y → LE.le (0 : (fun (x : Fin m) => Real) k) (WithLp.ofLp y k) → LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real fun (z : EuclideanSpace Real (Fin m)) => u (HAdd.hAdd x₀ (DFunLike.coe L z))) x) (fderiv Real (fderiv Real fun (z : EuclideanSpace Real (Fin m)) => u (HAdd.hAdd x₀ (DFunLike.coe L z))) y))) (HMul.hMul H (HPow.hPow (Norm.norm (HSub.hSub x y)) α))) → ∀ (x : EuclideanSpace Real (Fin m)), Membership.mem (Metric.ball x₀ (HDiv.hDiv s (HAdd.hAdd N (1 : Real)))) x → LE.le (0 : (fun (x : Fin m) => Real) k) (WithLp.ofLp x k) → ∀ (y : EuclideanSpace Real (Fin m)), Membership.mem (Metric.ball x₀ (HDiv.hDiv s (HAdd.hAdd N (1 : Real)))) y → LE.le (0 : (fun (x : Fin m) => Real) k) (WithLp.ofLp y k) → LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real u) x) (fderiv Real (fderiv Real u) y))) (HMul.hMul (HMul.hMul (HMul.hMul (HPow.hPow N (2 : Nat)) (HPow.hPow N α)) H) (HPow.hPow (Norm.norm (HSub.hSub x y)) α))
public abbrev _RestrCutD_t136 : Prop := ∀ {m : Nat} {α : Real}, LE.le (3 : Nat) m → ∀ (k : Fin m) {R : Real}, LT.lt (0 : Real) α → LT.lt α (1 : Real) → LT.lt (0 : Real) R → Exists fun (P : Real) => And (GT.gt P (0 : Real)) (∀ (χ : EuclideanSpace Real (Fin m) → Real), ContDiff Real (3 : WithTop ENat) χ → HasCompactSupport χ → LE.le (tsupport χ) (Metric.closedBall (0 : EuclideanSpace Real (Fin m)) R) → ∀ (N ε : Real), LE.le (0 : Real) N → LT.lt (0 : Real) ε → Exists fun (D : Real) => And (GT.gt D (0 : Real)) (∀ (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) (Matrix (Fin m) (Fin m) Real) α), LE.le (HMul.hMul (HMul.hMul (HMul.hMul (HMul.hMul P (Nat.cast m)) (Nat.cast m)) (Norm.norm B)) (HAdd.hAdd (1 : Real) (HPow.hPow (HAdd.hAdd (HMul.hMul (2 : Real) R) (1 : Real)) α))) (1 / 2 : Real) → LE.le (Norm.norm (HSub.hSub (OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) Real)) B)) N → ∀ (u : EuclideanSpace Real (Fin m) → Real), ContDiff Real (3 : WithTop ENat) u → HasCompactSupport u → (∀ (x : EuclideanSpace Real (Fin m)), Eq (WithLp.ofLp x k) (0 : (fun (x : Fin m) => Real) k) → Eq (u x) (0 : Real)) → ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) Real α) (H M : Real), LE.le (0 : Real) H → LE.le (0 : Real) M → (∀ (x : EuclideanSpace Real (Fin m)), LE.le (0 : (fun (x : Fin m) => Real) k) (WithLp.ofLp x k) → LE.le (abs (u x)) M) → (∀ (x : EuclideanSpace Real (Fin m)), LE.le (0 : (fun (x : Fin m) => Real) k) (WithLp.ofLp x k) → ∀ (y : EuclideanSpace Real (Fin m)), LE.le (0 : (fun (x : Fin m) => Real) k) (WithLp.ofLp y k) → LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real u) x) (fderiv Real (fderiv Real u) y))) (HMul.hMul H (HPow.hPow (Norm.norm (HSub.hSub x y)) α))) → (∀ (x : EuclideanSpace Real (Fin m)), LE.le (0 : (fun (x : Fin m) => Real) k) (WithLp.ofLp x k) → Ne (χ x) (0 : Real) → Eq (OAI.Analysis.PDE.Schauder.nondivergenceOperator (fun (y : EuclideanSpace Real (Fin m)) => HSub.hSub (1 : Matrix (Fin m) (Fin m) Real) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value B) y)) u x) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value F) x)) → ∀ (x : EuclideanSpace Real (Fin m)), LE.le (0 : (fun (x : Fin m) => Real) k) (WithLp.ofLp x k) → ∀ (y : EuclideanSpace Real (Fin m)), LE.le (0 : (fun (x : Fin m) => Real) k) (WithLp.ofLp y k) → LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real fun (z : EuclideanSpace Real (Fin m)) => HMul.hMul (χ z) (u z)) x) (fderiv Real (fderiv Real fun (z : EuclideanSpace Real (Fin m)) => HMul.hMul (χ z) (u z)) y))) (HMul.hMul (HAdd.hAdd (HMul.hMul ε H) (HMul.hMul D (HAdd.hAdd (Norm.norm F) M))) (HPow.hPow (Norm.norm (HSub.hSub x y)) α))))
public abbrev _RestrCutD_t137 : Prop := ∀ {m : Nat} {α : Real} (k : Fin m), LT.lt (0 : Real) α → LE.le α (1 : Real) → ∀ {ε : Real}, LT.lt (0 : Real) ε → Exists fun (B : Real) => And (GT.gt B (0 : Real)) (∀ (u : EuclideanSpace Real (Fin m) → Real), ContDiff Real (2 : WithTop ENat) u → HasCompactSupport u → ∀ (H M : Real), LE.le (0 : Real) H → LE.le (0 : Real) M → (∀ (x : EuclideanSpace Real (Fin m)), LE.le (0 : (fun (x : Fin m) => Real) k) (WithLp.ofLp x k) → LE.le (abs (u x)) M) → (∀ (x : EuclideanSpace Real (Fin m)), LE.le (0 : (fun (x : Fin m) => Real) k) (WithLp.ofLp x k) → ∀ (y : EuclideanSpace Real (Fin m)), LE.le (0 : (fun (x : Fin m) => Real) k) (WithLp.ofLp y k) → LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real u) x) (fderiv Real (fderiv Real u) y))) (HMul.hMul H (HPow.hPow (Norm.norm (HSub.hSub x y)) α))) → Exists fun (U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) Real α) => Exists fun (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace Real (Fin m)) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) Real) α) => And (∀ (x : EuclideanSpace Real (Fin m)), LE.le (0 : (fun (x : Fin m) => Real) k) (WithLp.ofLp x k) → Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value U) x) (u x)) (And (∀ (x : EuclideanSpace Real (Fin m)), LE.le (0 : (fun (x : Fin m) => Real) k) (WithLp.ofLp x k) → Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value V) x) (fderiv Real u x)) (And (LE.le (Norm.norm U) (HAdd.hAdd (HMul.hMul ε H) (HMul.hMul B M))) (LE.le (Norm.norm V) (HAdd.hAdd (HMul.hMul ε H) (HMul.hMul B M))))))
public abbrev _RestrCutD_t138 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (u : E → Real) {r : Real}, LT.lt (0 : Real) r → ∀ (x : E), LT.lt (Norm.norm x) r → Eq (fderiv Real (fderiv Real fun (y : E) => HMul.hMul (OAI.Analysis.PDE.Schauder.radialCutoff (E := E) r y) (u y)) x) (fderiv Real (fderiv Real u) x)
public abbrev _RestrCutD_t139 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] (u : E → Real) (x : E), Not (Membership.mem (tsupport u) x) → Eq (fderiv Real (fderiv Real u) x) (0 : ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E Real))
public abbrev _RestrCutD_t140 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] {n : Nat} (e : LinearIsometryEquiv (RingHom.id Real) E (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat))) (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real), ContDiff Real (3 : WithTop ENat) u → ∀ {Ω : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat))}, IsOpen Ω → DifferentiableOn Real f Ω → (∀ (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem Ω y → Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) (f y)) → ∀ (x v : E), Membership.mem Ω (DFunLike.coe e x) → Eq (OAI.Analysis.PDE.Elliptic.ellipticTrace (fun (y : E) => OAI.Analysis.PDE.Dirichlet.isometryConjugate e (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (DFunLike.coe e y)))) (OAI.Analysis.PDE.Dirichlet.directionalDerivative (Function.comp u (DFunLike.coe e)) v) x) (OAI.Analysis.PDE.Dirichlet.directionalDerivative f (DFunLike.coe e v) (DFunLike.coe e x))
public abbrev _RestrCutD_t141 : Prop := ∀ {m : Nat} {χ η u : EuclideanSpace Real (Fin m) → Real}, (∀ (x : EuclideanSpace Real (Fin m)), Membership.mem (tsupport χ) x → Filter.EventuallyEq (nhds x) η fun (x : EuclideanSpace Real (Fin m)) => (1 : Real)) → ∀ {x : EuclideanSpace Real (Fin m)}, Ne (χ x) (0 : Real) → Filter.EventuallyEq (nhds x) (fun (y : EuclideanSpace Real (Fin m)) => HMul.hMul (η y) (u y)) u
public abbrev _RestrCutD_t142 : Prop := ∀ {m : Nat} {χ η u : EuclideanSpace Real (Fin m) → Real}, (∀ (x : EuclideanSpace Real (Fin m)), Membership.mem (tsupport χ) x → Filter.EventuallyEq (nhds x) η fun (x : EuclideanSpace Real (Fin m)) => (1 : Real)) → ∀ (A : EuclideanSpace Real (Fin m) → Matrix (Fin m) (Fin m) Real) {x : EuclideanSpace Real (Fin m)}, Ne (χ x) (0 : Real) → Eq (OAI.Analysis.PDE.Schauder.nondivergenceOperator A (fun (y : EuclideanSpace Real (Fin m)) => HMul.hMul (η y) (u y)) x) (OAI.Analysis.PDE.Schauder.nondivergenceOperator A u x)
public abbrev _RestrCutD_t143 : Prop := ∀ {m : Nat} {χ η u : EuclideanSpace Real (Fin m) → Real}, (∀ (x : EuclideanSpace Real (Fin m)), Membership.mem (tsupport χ) x → Filter.EventuallyEq (nhds x) η fun (x : EuclideanSpace Real (Fin m)) => (1 : Real)) → Eq (fun (x : EuclideanSpace Real (Fin m)) => HMul.hMul (χ x) (HMul.hMul (η x) (u x))) fun (x : EuclideanSpace Real (Fin m)) => HMul.hMul (χ x) (u x)
public abbrev _RestrCutD_t144 : Prop := ∀ {m : Nat} (A : EuclideanSpace Real (Fin m) → Matrix (Fin m) (Fin m) Real) (u : EuclideanSpace Real (Fin m) → Real), ContDiff Real (2 : WithTop ENat) u → ∀ (P Q : Matrix (Fin m) (Fin m) Real), Eq (HMul.hMul P Q) (1 : Matrix (Fin m) (Fin m) Real) → ∀ (x₀ x : EuclideanSpace Real (Fin m)), Eq (OAI.Analysis.PDE.Schauder.nondivergenceOperator (fun (y : EuclideanSpace Real (Fin m)) => HMul.hMul (HMul.hMul Q (A (HAdd.hAdd x₀ (DFunLike.coe (Matrix.toEuclideanCLM (𝕜 := ℝ) P) y)))) (Matrix.transpose Q)) (fun (y : EuclideanSpace Real (Fin m)) => u (HAdd.hAdd x₀ (DFunLike.coe (Matrix.toEuclideanCLM (𝕜 := ℝ) P) y))) x) (OAI.Analysis.PDE.Schauder.nondivergenceOperator A u (HAdd.hAdd x₀ (DFunLike.coe (Matrix.toEuclideanCLM (𝕜 := ℝ) P) x)))
public abbrev _RestrCutD_t145 : Prop := True
public abbrev _RestrCutD_t146 : Prop := ∀ {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E ≃L[ℝ] E) {r N : ℝ} (hr : 0 < r) (hN : ‖L.symm.toContinuousLinearMap‖ ≤ N), ‖(OAI.Analysis.PDE.Schauder.scaledLinearEquiv L hr.ne').symm.toContinuousLinearMap‖ ≤ r⁻¹ * N
public abbrev _RestrCutD_t147 : Prop := ∀ {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E ≃L[ℝ] E) {r N : ℝ} (hr : 0 < r) (hN : ‖L.toContinuousLinearMap‖ ≤ N), ‖(OAI.Analysis.PDE.Schauder.scaledLinearEquiv L hr.ne').toContinuousLinearMap‖ ≤ r * N
public abbrev _RestrCutD_t148 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {α r N J Nb : Real} (hα : LE.le (0 : Real) α), LE.le (0 : Real) N → LE.le (0 : Real) J → LE.le (0 : Real) Nb → ∀ (b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α), LE.le (Norm.norm b) Nb → ∀ (x₀ : E) (T : ContinuousLinearEquiv (RingHom.id Real) E E), LE.le (Norm.norm (ContinuousLinearEquiv.toContinuousLinearMap T)) N → LE.le (Norm.norm (ContinuousLinearEquiv.toContinuousLinearMap (ContinuousLinearEquiv.symm T))) J → LE.le (Norm.norm (OAI.Analysis.PDE.Schauder.affineDriftHolder hα b x₀ T (HPow.hPow r (2 : Nat)))) (HMul.hMul (HMul.hMul (HMul.hMul (HPow.hPow r (2 : Nat)) J) (HAdd.hAdd (1 : Real) (HPow.hPow N α))) Nb)
public abbrev _RestrCutD_t149 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {α r N : Real} (hα : LE.le (0 : Real) α), LE.le (0 : Real) r → LE.le r (1 : Real) → LE.le (0 : Real) N → ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap E Real α) (x₀ : E) (T : ContinuousLinearMap (RingHom.id Real) E E), LE.le (Norm.norm T) N → LE.le (Norm.norm (HSMul.hSMul (HPow.hPow r (2 : Nat)) (OAI.Analysis.PDE.Schauder.holderLinearAffinePullback hα F x₀ T))) (HMul.hMul (HAdd.hAdd (1 : Real) (HPow.hPow N α)) (Norm.norm F))
public abbrev _RestrCutD_t150 : Prop := ∀ {m : Nat} (P Q A : Matrix (Fin m) (Fin m) Real), Eq (HMul.hMul P Q) (1 : Matrix (Fin m) (Fin m) Real) → Eq (HMul.hMul Q P) (1 : Matrix (Fin m) (Fin m) Real) → Matrix.PosDef A → Matrix.PosDef (HMul.hMul (HMul.hMul Q A) (Matrix.transpose Q))
public abbrev _RestrCutD_t151 : Prop := ∀ {m : Nat} (A : Matrix (Fin m) (Fin m) Real) {t : Real}, LE.le (0 : Real) t → LE.le t (1 : Real) → (Ne t (0 : Real) → Matrix.PosDef A) → Matrix.PosDef (HSub.hSub (1 : Matrix (Fin m) (Fin m) Real) (HSMul.hSMul t (HSub.hSub (1 : Matrix (Fin m) (Fin m) Real) A)))
public abbrev _RestrCutD_t152 : Prop := ∀ {m : Nat} (J A : ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) (EuclideanSpace Real (Fin m))), LinearMap.IsSymmetric (ContinuousLinearMap.toLinearMap A) → LinearMap.IsSymmetric (ContinuousLinearMap.toLinearMap (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A))
public abbrev _RestrCutD_t153 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] (L : ContinuousLinearEquiv (RingHom.id Real) E E) {r : Real} (hr : Ne r (0 : Real)) (x : E), Eq (DFunLike.coe (OAI.Analysis.PDE.Schauder.scaledLinearEquiv L hr) x) (DFunLike.coe L (HSMul.hSMul r x))
public abbrev _RestrCutD_t154 : Prop := ∀ {m : Nat} (k : Fin m) (L : ContinuousLinearEquiv (RingHom.id Real) (EuclideanSpace Real (Fin m)) (EuclideanSpace Real (Fin m))) (x₀ : EuclideanSpace Real (Fin m)), Eq (WithLp.ofLp x₀ k) (0 : (fun (x : Fin m) => Real) k) → ∀ {r c : Real}, (∀ (x : EuclideanSpace Real (Fin m)), Eq (WithLp.ofLp (DFunLike.coe L x) k) (HMul.hMul c (WithLp.ofLp x k))) → ∀ (x : EuclideanSpace Real (Fin m)), Eq (WithLp.ofLp (HAdd.hAdd x₀ (DFunLike.coe L (HSMul.hSMul r x))) k) (HMul.hMul (HMul.hMul r c) (WithLp.ofLp x k))
public abbrev _RestrCutD_t155 : Prop := ∀ {m : Nat} (L : ContinuousLinearEquiv (RingHom.id Real) (EuclideanSpace Real (Fin m)) (EuclideanSpace Real (Fin m))) (x₀ : EuclideanSpace Real (Fin m)) {r N ρ : Real}, LT.lt (0 : Real) r → LE.le (0 : Real) N → LE.le (Norm.norm (ContinuousLinearEquiv.toContinuousLinearMap L)) N → LT.lt r (HDiv.hDiv ρ (HAdd.hAdd N (1 : Real))) → ∀ (x : EuclideanSpace Real (Fin m)), LE.le (Norm.norm x) (1 : Real) → Membership.mem (Metric.ball x₀ ρ) (HAdd.hAdd x₀ (DFunLike.coe L (HSMul.hSMul r x)))
public abbrev _RestrCutD_t156 : Prop := ∀ {K Q D ε H M F F' : Real}, LE.le (0 : Real) K → LE.le (0 : Real) Q → LE.le (0 : Real) D → LE.le (0 : Real) ε → LE.le (0 : Real) H → LE.le (0 : Real) M → LE.le (0 : Real) F → LE.le F' (HMul.hMul Q F) → LE.le (HMul.hMul K (HAdd.hAdd (HMul.hMul (HDiv.hDiv ε (HAdd.hAdd K (1 : Real))) H) (HMul.hMul D (HAdd.hAdd F' M)))) (HAdd.hAdd (HMul.hMul ε H) (HMul.hMul (HMul.hMul (HMul.hMul (HAdd.hAdd K (1 : Real)) D) (HAdd.hAdd Q (1 : Real))) (HAdd.hAdd F M)))
public abbrev _RestrCutD_t157 : Prop := ∀ {m : Nat} (A : ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) (EuclideanSpace Real (Fin m))), LinearMap.IsSymmetric (ContinuousLinearMap.toLinearMap A) → Eq (Matrix.toEuclideanCLM (𝕜 := ℝ) (DFunLike.coe OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix A)) A
public abbrev _RestrCutD_t158 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] {r : Real}, LT.lt (0 : Real) r → LE.le (tsupport (OAI.Analysis.PDE.Schauder.radialCutoff (E := E) r)) (Metric.closedBall (0 : E) (HMul.hMul (2 : Real) r))
public abbrev _RestrCutD_t159 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] (r : E → Real), ContDiff Real (1 : WithTop ENat) r → (∀ (x : E), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) E Real)) → Eq (closure (Set.ofPred fun (x : E) => LT.lt (r x) (0 : Real))) (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))
public abbrev _RestrCutD_t160 : Prop := ∀ {m : Nat} (J : Finset (Fin (HAdd.hAdd m (1 : Nat)))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m), LE.le a b → (∀ (i : Fin (HAdd.hAdd m (1 : Nat))), Membership.mem J i → LT.lt (a i) (b i)) → ∀ (r : OAI.Analysis.PDE.Variational.CellCoordinates m → Real), ContDiff Real (WithTop.some Top.top) r → (∀ (z : (Subtype fun (x : Fin (HAdd.hAdd m (1 : Nat))) => Membership.mem J x) → Int) (x : OAI.Analysis.PDE.Variational.CellCoordinates m), LT.lt (r (HAdd.hAdd x (DFunLike.coe (OAI.Analysis.PDE.Variational.coordinatePeriodShift J (HSub.hSub b a)) z))) (0 : Real) → LT.lt (r x) (0 : Real)) → ∀ (k : Fin (HAdd.hAdd m (1 : Nat))), Not (Membership.mem J k) → ∀ (A : OAI.Analysis.PDE.Variational.CellCoordinates m → ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Variational.CellVectors m) (OAI.Analysis.PDE.Variational.CellVectors m)), ContDiff Real (WithTop.some Top.top) A → (∀ (z : (Subtype fun (x : Fin (HAdd.hAdd m (1 : Nat))) => Membership.mem J x) → Int) (x : OAI.Analysis.PDE.Variational.CellCoordinates m), Eq (A (HAdd.hAdd x (DFunLike.coe (OAI.Analysis.PDE.Variational.coordinatePeriodShift J (HSub.hSub b a)) z))) (A x)) → ∀ (g : OAI.Analysis.PDE.Variational.CellCoordinates m → Real), ContDiff Real (WithTop.some Top.top) g → (∀ (z : (Subtype fun (x : Fin (HAdd.hAdd m (1 : Nat))) => Membership.mem J x) → Int) (x : OAI.Analysis.PDE.Variational.CellCoordinates m), Eq (g (HAdd.hAdd x (DFunLike.coe (OAI.Analysis.PDE.Variational.coordinatePeriodShift J (HSub.hSub b a)) z))) (g x)) → ∀ {V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}, IsOpen V → ∀ {lam : Real}, LT.lt (0 : Real) lam → (∀ (x : OAI.Analysis.PDE.Variational.CellCoordinates m), Membership.mem V x → ∀ (z : OAI.Analysis.PDE.Variational.CellVectors m), LE.le (HMul.hMul lam (HPow.hPow (Norm.norm z) (2 : Nat))) (Inner.inner Real (DFunLike.coe (A x) z) z)) → (∀ (x : OAI.Analysis.PDE.Variational.CellCoordinates m), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Variational.CellCoordinates m) Real)) → LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => LE.le (r x) (0 : Real)) (OAI.Analysis.PDE.Variational.transverseInterior J a b) → LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Variational.CellCoordinates m) => LE.le (r x) (0 : Real)) V → ∀ (q : Nat), LE.le (2 : Nat) q → Exists fun (v : OAI.Analysis.PDE.Variational.CellCoordinates m → Real) => And (ContDiff Real (Nat.cast q) v) (And (∀ (z : (Subtype fun (x : Fin (HAdd.hAdd m (1 : Nat))) => Membership.mem J x) → Int) (x : OAI.Analysis.PDE.Variational.CellCoordinates m), Eq (v (HAdd.hAdd x (DFunLike.coe (OAI.Analysis.PDE.Variational.coordinatePeriodShift J (HSub.hSub b a)) z))) (v x)) (And (∀ (x : OAI.Analysis.PDE.Variational.CellCoordinates m), Eq (r x) (0 : Real) → Eq (v x) (0 : Real)) (∀ (x : OAI.Analysis.PDE.Variational.CellCoordinates m), LT.lt (r x) (0 : Real) → Eq (Neg.neg (OAI.Analysis.PDE.Weak.classicalDivergence (fun (y : OAI.Analysis.PDE.Variational.CellCoordinates m) => DFunLike.coe (A y) (OAI.Analysis.PDE.Variational.cellGradient v y)) x)) (g x))))
public class RestrCutD : Prop where
  t0 : _RestrCutD_t0
  t1 : _RestrCutD_t1
  t2 : _RestrCutD_t2
  t3 : _RestrCutD_t3
  t4 : _RestrCutD_t4
  t5 : _RestrCutD_t5
  t6 : _RestrCutD_t6
  t7 : _RestrCutD_t7
  t8 : _RestrCutD_t8
  t9 : _RestrCutD_t9
  t10 : _RestrCutD_t10
  t11 : _RestrCutD_t11
  t12 : _RestrCutD_t12
  t13 : _RestrCutD_t13
  t14 : _RestrCutD_t14
  t15 : _RestrCutD_t15
  t16 : _RestrCutD_t16
  t17 : _RestrCutD_t17
  t18 : _RestrCutD_t18
  t19 : _RestrCutD_t19
  t20 : _RestrCutD_t20
  t21 : _RestrCutD_t21
  t22 : _RestrCutD_t22
  t23 : _RestrCutD_t23
  t24 : _RestrCutD_t24
  t25 : _RestrCutD_t25
  t26 : _RestrCutD_t26
  t27 : _RestrCutD_t27
  t28 : _RestrCutD_t28
  t29 : _RestrCutD_t29
  t30 : _RestrCutD_t30
  t31 : _RestrCutD_t31
  t32 : _RestrCutD_t32
  t33 : _RestrCutD_t33
  t34 : _RestrCutD_t34
  t35 : _RestrCutD_t35
  t36 : _RestrCutD_t36
  t37 : _RestrCutD_t37
  t38 : _RestrCutD_t38
  t39 : _RestrCutD_t39
  t40 : _RestrCutD_t40
  t41 : _RestrCutD_t41
  t42 : _RestrCutD_t42
  t43 : _RestrCutD_t43
  t44 : _RestrCutD_t44
  t45 : _RestrCutD_t45
  t46 : _RestrCutD_t46
  t47 : _RestrCutD_t47
  t48 : _RestrCutD_t48
  t49 : _RestrCutD_t49
  t50 : _RestrCutD_t50
  t51 : _RestrCutD_t51
  t52 : _RestrCutD_t52
  t53 : _RestrCutD_t53
  t54 : _RestrCutD_t54
  t55 : _RestrCutD_t55
  t56 : _RestrCutD_t56
  t57 : _RestrCutD_t57
  t58 : _RestrCutD_t58
  t59 : _RestrCutD_t59
  t60 : _RestrCutD_t60
  t61 : _RestrCutD_t61
  t62 : _RestrCutD_t62
  t63 : _RestrCutD_t63
  t64 : _RestrCutD_t64
  t65 : _RestrCutD_t65
  t66 : _RestrCutD_t66
  t67 : _RestrCutD_t67
  t68 : _RestrCutD_t68
  t69 : _RestrCutD_t69
  t70 : _RestrCutD_t70
  t71 : _RestrCutD_t71
  t72 : _RestrCutD_t72
  t73 : _RestrCutD_t73
  t74 : _RestrCutD_t74
  t75 : _RestrCutD_t75
  t76 : _RestrCutD_t76
  t77 : _RestrCutD_t77
  t78 : _RestrCutD_t78
  t79 : _RestrCutD_t79
  t80 : _RestrCutD_t80
  t81 : _RestrCutD_t81
  t82 : _RestrCutD_t82
  t83 : _RestrCutD_t83
  t84 : _RestrCutD_t84
  t85 : _RestrCutD_t85
  t86 : _RestrCutD_t86
  t87 : _RestrCutD_t87
  t88 : _RestrCutD_t88
  t89 : _RestrCutD_t89
  t90 : _RestrCutD_t90
  t91 : _RestrCutD_t91
  t92 : _RestrCutD_t92
  t93 : _RestrCutD_t93
  t94 : _RestrCutD_t94
  t95 : _RestrCutD_t95
  t96 : _RestrCutD_t96
  t97 : _RestrCutD_t97
  t98 : _RestrCutD_t98
  t99 : _RestrCutD_t99
  t100 : _RestrCutD_t100
  t101 : _RestrCutD_t101
  t102 : _RestrCutD_t102
  t103 : _RestrCutD_t103
  t104 : _RestrCutD_t104
  t105 : _RestrCutD_t105
  t106 : _RestrCutD_t106
  t107 : _RestrCutD_t107
  t108 : _RestrCutD_t108
  t109 : _RestrCutD_t109
  t110 : _RestrCutD_t110
  t111 : _RestrCutD_t111
  t112 : _RestrCutD_t112
  t113 : _RestrCutD_t113
  t114 : _RestrCutD_t114
  t115 : _RestrCutD_t115
  t116 : _RestrCutD_t116
  t117 : _RestrCutD_t117
  t118 : _RestrCutD_t118
  t119 : _RestrCutD_t119
  t120 : _RestrCutD_t120
  t121 : _RestrCutD_t121
  t122 : _RestrCutD_t122
  t123 : _RestrCutD_t123
  t124 : _RestrCutD_t124
  t125 : _RestrCutD_t125
  t126 : _RestrCutD_t126
  t127 : _RestrCutD_t127
  t128 : _RestrCutD_t128
  t129 : _RestrCutD_t129
  t130 : _RestrCutD_t130
  t131 : _RestrCutD_t131
  t132 : _RestrCutD_t132
  t133 : _RestrCutD_t133
  t134 : _RestrCutD_t134
  t135 : _RestrCutD_t135
  t136 : _RestrCutD_t136
  t137 : _RestrCutD_t137
  t138 : _RestrCutD_t138
  t139 : _RestrCutD_t139
  t140 : _RestrCutD_t140
  t141 : _RestrCutD_t141
  t142 : _RestrCutD_t142
  t143 : _RestrCutD_t143
  t144 : _RestrCutD_t144
  t145 : _RestrCutD_t145
  t146 : _RestrCutD_t146
  t147 : _RestrCutD_t147
  t148 : _RestrCutD_t148
  t149 : _RestrCutD_t149
  t150 : _RestrCutD_t150
  t151 : _RestrCutD_t151
  t152 : _RestrCutD_t152
  t153 : _RestrCutD_t153
  t154 : _RestrCutD_t154
  t155 : _RestrCutD_t155
  t156 : _RestrCutD_t156
  t157 : _RestrCutD_t157
  t158 : _RestrCutD_t158
  t159 : _RestrCutD_t159
  t160 : _RestrCutD_t160
end

section
namespace OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := ∀ [_ca : RestrCutA] [_cb : RestrCutB] [_cc : RestrCutC], RestrCutD
def H2 : Prop := ∀ [_ca : RestrCutA] [_cb : RestrCutB] [_cc : RestrCutC], RestrCutD → OAI.LS_SM.m1 → OAI.LS_SM.m2 → OAI.LS_SM.m3 → OAI.LS_SM.m4 → ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p → ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α → ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (OMA.S_wpc_local_smoothing_conjecture.Space n) ℂ, MeasureTheory.MemLp (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) ∧ MeasureTheory.MemLp (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ∧ MeasureTheory.eLpNorm (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ≤ ENNReal.ofReal C * MeasureTheory.eLpNorm (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) MeasureTheory.volume
theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hcA hcB hcC => @h2 hcA hcB hcC (@h1 hcA hcB hcC)
end OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
