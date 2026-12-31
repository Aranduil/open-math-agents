import OMAReductions.R_wp_falconer_s_conjecture_R2_H2_R2_H2_R1_H2_R1
/-!
-- Source: https://github.com/openai/math/tree/main/lean/OAI/MeasureTheory/Falconer (Apache-2.0)
-- Credit: OpenAI; @laurilehtinen (Lean v4.33.1 skeleton block B03 R: F04+F05)
-/
section
open scoped Classical BigOperators
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
public def graphSmoothDomain : Set (Plane × ℝ) := {p | p.1 ≠ 0}
public noncomputable def graphFourSymbolProduct (F : Fin 4 → (Plane × ℝ) → ℂ)
    (p : Plane × ℝ) : ℂ := (F 0 p * conj (F 1 p)) * (F 2 p * conj (F 3 p))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric
open scoped ContDiff ComplexConjugate
public noncomputable def graphFixedSign (plus : Bool) (p : Plane × ℝ) : ℂ :=
  if plus then (graphSignPlus (graphAlgebraicDirection true p, graphAlgebraicDirection false p) : ℝ)
  else (graphSignMinus (graphAlgebraicDirection true p, -graphAlgebraicDirection false p) : ℝ)
public noncomputable def graphShellJacobian (Ψ : ℝ → ℝ) (p : Plane × ℝ) : ℂ :=
  ((‖p.1‖*Real.sqrt (1+p.2^2))⁻¹ * Ψ (‖p.1‖*Real.sqrt (1+p.2^2)/2) : ℝ)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Filter
open scoped ContDiff Topology ComplexConjugate
public structure GraphDerivativeBound (n : ℕ) (f : (Plane × ℝ) → ℂ) (C D : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f graphSmoothDomain
  bound : ∀ j ≤ n, ∀ (η : Plane) (z : ℝ), ‖η‖ ≤ 8 → |z| ≤ 4 → 1/8 ≤ ‖η‖ →
    ‖iteratedFDeriv ℝ j f (η,z)‖ ≤ C*D^j
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff ComplexConjugate
public noncomputable def graphBinPullback (δ : ℝ) (S : Finset ℕ) (plus : Bool) (c : ℝ) :
    (Plane × ℝ) → ℂ := graphAngularPullback
      (fun θ => ((∑ k ∈ S, periodicAngularBin (angularBinCount δ) k θ : ℝ):ℂ)) plus c
public noncomputable def graphConePullback (plus : Bool) (c : ℝ) : (Plane × ℝ) → ℂ :=
  graphAngularPullback (fun θ => sourceConeCircle 0 (sourceUnitDirection θ)) plus c
public noncomputable def graphWeightPullback (distance plus : Bool) (axis δ : ℝ) (j k : ℕ)
    (p : Plane × ℝ) : ℂ := graphSourceWeight distance plus axis (angularBinCount δ) j k
      (sourceUnitDirection (graphPlaneAngle p.1+Real.arctan p.2),
        sourceUnitDirection (graphPlaneAngle p.1-Real.arctan p.2+graphSourceChartAxis distance plus))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
public noncomputable def graphAmplitudePullback (b : Fin 4 → Plane → UnitCircle → ℂ)
    (x : Fin 4 → Plane) (distance plus : Bool) (axis δ : ℝ) (j k : ℕ)
    (Ψ : ℝ → ℝ) (p : Plane × ℝ) : ℂ :=
  graphShellJacobian Ψ p * graphFourAmplitude b
    (graphSourceWeight distance plus axis (angularBinCount δ) j k) x
      (sourceUnitDirection (graphPlaneAngle p.1+Real.arctan p.2))
      (sourceUnitDirection (graphPlaneAngle p.1-Real.arctan p.2+graphSourceChartAxis distance plus))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
public noncomputable def sourceGraphFourTransform
    (ρ : Fin 4 → Measure Plane) (X : Fin 4 → Set Plane) (M : Fin 4 → ℝ)
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (r : ℝ) (u v : UnitCircle) : ℂ :=
  W (u,v) *
    (sourceAngularTransform (ρ 0) (X 0) (M 0) (b 0) r u *
      conj (sourceAngularTransform (ρ 1) (X 1) (M 1) (b 1) r u)) *
    (sourceAngularTransform (ρ 2) (X 2) (M 2) (b 2) r v *
      conj (sourceAngularTransform (ρ 3) (X 3) (M 3) (b 3) r v))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric Filter MeasureTheory
open scoped ContDiff Topology
public def graphAmplitudeCompact : Set (Plane × ℝ) :=
  (closedBall 0 8 ×ˢ Icc (-4) 4) ∩ {p | 1/8 ≤ ‖p.1‖}
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
public noncomputable def graphSourceEndpoints (distance plus : Bool) (p : Plane × ℝ) : UnitCircle × UnitCircle :=
  (sourceUnitDirection (graphPlaneAngle p.1+Real.arctan p.2),
    sourceUnitDirection (graphPlaneAngle p.1-Real.arctan p.2+graphSourceChartAxis distance plus))
public def GraphSourceRepresentative (distance plus : Bool) (axis δ : ℝ) (j k : ℕ)
    (q : UnitCircle × UnitCircle) : Prop :=
  q ∈ tsupport (graphSourceWeight distance plus axis (angularBinCount δ) j k) ∧
    ∀ w ∈ tsupport (graphSourceWeight distance plus axis (angularBinCount δ) j k),
    |graphChartZ (w.1:Plane) (graphSourceSign distance plus • (w.2:Plane))-
      graphChartZ (q.1:Plane) (graphSourceSign distance plus • (q.2:Plane))|+
    dist (graphChartAxis (w.1:Plane) (graphSourceSign distance plus • (w.2:Plane)))
      (graphChartAxis (q.1:Plane) (graphSourceSign distance plus • (q.2:Plane))) ≤ 112*δ
theorem graphSourceRepresentative_exists {δ : ℝ} (hδ : 0 < δ) (hcap : δ ≤ 2*Real.pi)
    (distance plus : Bool) (axis : ℝ) (j k : ℕ)
    (hS : (tsupport (graphSourceWeight distance plus axis (angularBinCount δ) j k)).Nonempty) :
    ∃ q, GraphSourceRepresentative distance plus axis δ j k q :=
  graphSourceWeight_complete_representative hδ hcap distance plus axis j k hS
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
public noncomputable def graphNonedgeDerivativeScale (N : ℕ) (sig u : ℝ) : ℝ :=
  (2:ℝ)^u * ((2:ℝ)^N)^(4*sig)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
public def graphSlotParent (distance : Bool) (X Y : DyadicSquare) (l : Fin 4) : DyadicSquare :=
  if distance then (if l = 0 ∨ l = 3 then X else Y) else (if l.val < 2 then X else Y)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
public noncomputable def graphNonedgeThreshold (N : ℕ) (sig p : ℝ) : ℝ :=
  (2:ℝ)^(-p)*((2:ℝ)^N)^(30*sig)
public noncomputable def graphRepresentativeZ (distance plus : Bool) (q : UnitCircle × UnitCircle) : ℝ :=
  graphChartZ (q.1:Plane) (graphSourceSign distance plus • (q.2:Plane))
public noncomputable def graphRepresentativeAxis (distance plus : Bool) (q : UnitCircle × UnitCircle) : Plane :=
  graphChartAxis (q.1:Plane) (graphSourceSign distance plus • (q.2:Plane))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def graphPointIntegral (f : Plane × ℝ → ℂ) (v s : ℝ) (x y : Plane) : ℂ :=
  ∫ z : ℝ, ∫ η : Plane, Complex.exp (Complex.I*Complex.ofReal
    ((2:ℝ)^v*inner ℝ η (graphA z x+s • graphB z y)))*f (η,z)
public def GraphNonedge (N : ℕ) (sig p s z₀ : ℝ) (e₀ v₀ w₀ : Plane) : Prop :=
  graphNonedgeThreshold N sig p < ‖graphA z₀ v₀+s • graphB z₀ w₀‖ ∨
    graphNonedgeThreshold N sig p < |inner ℝ e₀ (graphDerivative s v₀ w₀)|
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def graphOriginalTerm (ρ : Fin 4 → Measure Plane) (X : Fin 4 → Set Plane)
    (M : Fin 4 → ℝ) (b : Fin 4 → Plane → UnitCircle → ℂ)
    (distance plus : Bool) (axis δ v : ℝ) (j k : ℕ) (Ψ : ℝ → ℝ) : ℂ :=
  ((2:ℝ)^v)⁻¹ • (∫ r : ℝ, ∫ u, ∫ w, Ψ (r/(2:ℝ)^v) •
    sourceGraphFourTransform ρ X M b (graphSourceWeight distance plus axis (angularBinCount δ) j k) r u w
      ∂sourceArcLength ∂sourceArcLength)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
public noncomputable def graphBinCountConstant (c₀ : ℝ) : ℝ := 4*Real.pi*max 1 c₀⁻¹
public abbrev GraphCellQuadIndex := (CellPath × CellPath) × (CellPath × CellPath)
public abbrev GraphNonedgeIndex := GraphCellQuadIndex × ((ℕ × ℕ) × Bool)
public def graphCellQuadIndices (p : ℕ) : Finset GraphCellQuadIndex :=
  ((dyadicPaths p).product (dyadicPaths p)).product ((dyadicPaths p).product (dyadicPaths p))
public def graphNonedgeIndices (p n : ℕ) : Finset GraphNonedgeIndex :=
  (graphCellQuadIndices p).product (((Finset.range n).product (Finset.range n)).product Finset.univ)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public def graphQuadPath (q : GraphCellQuadIndex) (l : Fin 4) : CellPath :=
  ![q.1.1,q.1.2,q.2.1,q.2.2] l
public noncomputable def graphQuadCells (Q : Fin 4 → DyadicSquare) (q : GraphCellQuadIndex) (l : Fin 4) : DyadicSquare :=
  (Q l).descendant (graphQuadPath q l)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
public noncomputable def graphProfileCoefficient (N : ℕ) (mass : Fin 4 → ℝ → ℝ) (a p : ℝ) : ℝ :=
  ∏ l : Fin 4, ((2:ℝ)^N)^(-mass l p) / ((2:ℝ)^N)^(-mass l a)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
public noncomputable def graphChosenRepresentative {δ : ℝ} (hδ : 0 < δ) (hcap : δ ≤ 2*Real.pi)
    (distance plus : Bool) (axis : ℝ) (j k : ℕ) : UnitCircle × UnitCircle := by
  classical
  exact if hs : (tsupport (graphSourceWeight distance plus axis (angularBinCount δ) j k)).Nonempty then
    Classical.choose (graphSourceRepresentative_exists hδ hcap distance plus axis j k hs)
  else (sourceUnitDirection 0,sourceUnitDirection 0)
public def GraphRetainedEdge (N : ℕ) (sig p : ℝ) (distance plus : Bool)
    (P : Fin 4 → DyadicSquare) (q : UnitCircle × UnitCircle) : Prop :=
  ‖graphA (graphRepresentativeZ distance plus q) ((P 0).center-(P 1).center)+
    graphSourceSign distance plus • graphB (graphRepresentativeZ distance plus q) ((P 2).center-(P 3).center)‖ ≤
      graphNonedgeThreshold N sig p ∧
  (distance = false → |inner ℝ (graphRepresentativeAxis distance plus q)
    (graphDerivative (graphSourceSign distance plus) ((P 0).center-(P 1).center)
      ((P 2).center-(P 3).center))| ≤ graphNonedgeThreshold N sig p)
public noncomputable def graphRetainedIndices (I : Finset GraphNonedgeIndex) (N : ℕ) (sig p : ℝ)
    (distance : Bool) (Q : Fin 4 → DyadicSquare) (q : (ℕ × ℕ) × Bool → UnitCircle × UnitCircle) :
    Finset GraphNonedgeIndex := by
  classical
  exact I.filter (fun e => GraphRetainedEdge N sig p distance e.2.2 (graphQuadCells Q e.1) (q e.2))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public def AngularLabelEligible (ρ : Measure Plane) (X : Set Plane)
    (b : Plane → UnitCircle → ℂ) (n j : ℕ) : Prop :=
  ∃ ω ∈ tsupport (circleAngularBin n j), ¬ ∀ᵐ x ∂ρ.restrict X, b x ω = 0
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def productPairCells (Q₁ Q₂ : DyadicSquare) (row col : CellPath × CellPath) :
    Fin 4 → DyadicSquare :=
  ![Q₁.descendant row.1,Q₁.descendant col.1,Q₂.descendant row.2,Q₂.descendant col.2]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def sourceProductRelativeIndices (X Y : DyadicSquare)
    (ρ ν : Measure Plane) (n m : ℕ) : Finset GraphNonedgeIndex :=
  (((occupiedAnchorPaths X ρ n) ×ˢ (occupiedAnchorPaths X ρ n)) ×ˢ
    ((occupiedAnchorPaths Y ν n) ×ˢ (occupiedAnchorPaths Y ν n))) ×ˢ
      (((Finset.range m) ×ˢ (Finset.range m)) ×ˢ Finset.univ)
public def sourceProductGraphIndex (A B : CellPath) (e : GraphNonedgeIndex) : GraphNonedgeIndex :=
  (((A++e.1.1.1,A++e.1.1.2),(B++e.1.2.1,B++e.1.2.2)),e.2)
public noncomputable def sourceProductGraphIndices (X Y : DyadicSquare)
    (ρ ν : Measure Plane) (n m : ℕ) (A B : CellPath) : Finset GraphNonedgeIndex := by
  classical
  exact (sourceProductRelativeIndices X Y ρ ν n m).image (sourceProductGraphIndex A B)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal ComplexConjugate
public noncomputable def sourceRealAngularMoment (U : ℝ × UnitCircle → ℂ) (r : ℝ) : ℝ :=
  ∫ u, ‖U (r,u)‖^2 ∂sourceArcLength
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
public def graphProductSlotBin (j k : ℕ) (l : Fin 4) : ℕ := ![j,j,k,k] l
public def GraphProductEligible (ρ : Fin 4 → Measure Plane) (X : Fin 4 → Set Plane)
    (b : Fin 4 → Plane → UnitCircle → ℂ) (m j k : ℕ) : Prop :=
  ∀ l, AngularLabelEligible (ρ l) (X l) (b l) m (graphProductSlotBin j k l)
public def GraphProductIndexEligible (ρ : Fin 4 → Measure Plane) (Q : Fin 4 → DyadicSquare)
    (b : Fin 4 → Plane → UnitCircle → ℂ) (m : ℕ) (e : GraphNonedgeIndex) : Prop :=
  GraphProductEligible ρ (fun l => (graphQuadCells Q e.1 l).carrier) b m e.2.1.1 e.2.1.2
public noncomputable def graphProductEligibleIndices (I : Finset GraphNonedgeIndex)
    (ρ : Fin 4 → Measure Plane) (Q : Fin 4 → DyadicSquare)
    (b : Fin 4 → Plane → UnitCircle → ℂ) (m : ℕ) : Finset GraphNonedgeIndex := by
  classical
  exact I.filter (GraphProductIndexEligible ρ Q b m)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public def productMatrixIndex (row col : CellPath × CellPath) (j b : ℕ) (plus : Bool) : GraphNonedgeIndex :=
  (((row.1,col.1),(row.2,col.2)),((j,b),plus))
public noncomputable def productMatrixNeighbors (I : Finset GraphNonedgeIndex) (p j b : ℕ)
    (plus reverse : Bool) (row : CellPath × CellPath) : Finset (CellPath × CellPath) := by
  classical
  exact ((dyadicPaths p) ×ˢ (dyadicPaths p)).filter (fun col =>
    (if reverse then productMatrixIndex col row j b plus else productMatrixIndex row col j b plus) ∈ I)
public noncomputable def sourceRetainedProductIndices
    (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane) (β γ : Plane → UnitCircle → ℂ)
    (A B : CellPath) (a n m N : ℕ) (sig : ℝ)
    (rep : (ℕ × ℕ) × Bool → UnitCircle × UnitCircle) : Finset GraphNonedgeIndex :=
  graphProductEligibleIndices
    (graphRetainedIndices
      (sourceProductGraphIndices (Q₁.descendant A) (Q₂.descendant B) ρ ν n m A B)
      N sig (a+n) false ![Q₁,Q₁,Q₂,Q₂] rep)
    ![ρ,ρ,ν,ν] ![Q₁,Q₁,Q₂,Q₂] ![β,β,γ,γ] m
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def activeProductMatrixNeighbors (I : Finset GraphNonedgeIndex)
    (p j b : ℕ) (θ : ℝ) (plus reverse : Bool) (row : CellPath × CellPath) :
    Finset (CellPath × CellPath) := by
  classical
  exact if (tsupport (graphSourceWeight false plus 0 (angularBinCount θ) j b)).Nonempty
    then productMatrixNeighbors I p j b plus reverse row else ∅
public noncomputable def graphSupportedProductIndices (I : Finset GraphNonedgeIndex) (θ : ℝ) :
    Finset GraphNonedgeIndex := by
  classical
  exact I.filter (fun e => (tsupport (graphSourceWeight false e.2.2 0
    (angularBinCount θ) e.2.1.1 e.2.1.2)).Nonempty)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def sourceProductVertices (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane)
    (A B : CellPath) (n : ℕ) : Finset (CellPath × CellPath) :=
  ((occupiedAnchorPaths (Q₁.descendant A) ρ n).image (fun c => A++c)) ×ˢ
    ((occupiedAnchorPaths (Q₂.descendant B) ν n).image (fun c => B++c))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
public def angularNear (Q₁ Q₂ : DyadicSquare) (p : ℕ)
    (row col : CellPath × CellPath) : Prop :=
  dist (Q₁.descendant row.1).center (Q₁.descendant col.1).center ≤ 20/(2:ℝ)^p ∧
  dist (Q₂.descendant row.2).center (Q₂.descendant col.2).center ≤ 20/(2:ℝ)^p
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
public noncomputable def sourceFarBuffer (N L : ℕ) (sig : ℝ) : ℕ :=
  max L ⌈10*sig*(N:ℝ)⌉₊
theorem sourceFarBuffer_ge_length (N L : ℕ) (sig : ℝ) : L ≤ sourceFarBuffer N L sig :=
  le_max_left _ _
theorem sourceFarBuffer_ge_slack (N L : ℕ) (sig : ℝ) :
    10*sig*(N:ℝ) ≤ (sourceFarBuffer N L sig:ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
theorem prefix_policy_geometry (A : ℕ → ℝ) {N q a t : ℕ}
    (hq : 0 < q) (htN : t ≤ N) (hw : a+100*q < t)
    (hpref : 2*policyDepth A N q a t ≤ a+t) :
    let p := policyDepth A N q a t
    a < p ∧ p ≤ t ∧ q ≤ p-a ∧ 2*(p-a) ≤ t-a ∧
      PolicyDescriptor.parallel a p ∈ policyDescriptorList A N q a t := by
  classical
  have hp := policyDepth_interior A hq (policyBlocks_nonempty hq htN hw)
  dsimp only
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨(a,t),?_,?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,
      le_rfl,le_rfl,hw⟩
  · change PolicyDescriptor.parallel a (policyDepth A N q a t) ∈ originDescriptors A N q a t
    apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    refine ⟨a,Finset.mem_Ico.mpr ⟨?_,by omega⟩,rfl⟩
    have he : min (policyDepth A N q a t-a) (t-policyDepth A N q a t) =
        policyDepth A N q a t-a := min_eq_left (by omega)
    rw [he]
    omega
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
public noncomputable def remainingPolicyDescriptors (A : ℕ → ℝ) (N q a₀ t₀ a : ℕ) : Finset PolicyDescriptor :=
  (policyDescriptorList A N q a₀ t₀).filter fun b => a < descriptorAnchor b
 theorem policyDescriptor_anchor_gt_left (A : ℕ → ℝ) {N q a t : ℕ} (hq : 0 < q)
    {d : PolicyDescriptor} (hd : d ∈ policyDescriptorList A N q a t) : a < descriptorAnchor d := by
  obtain ⟨z,hz,hd⟩ := Finset.mem_biUnion.mp hd
  obtain ⟨hz,ha,_,hwide⟩ := Finset.mem_filter.mp hz
  have huN : z.2 ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hz).2)
  have hp := policyDepth_interior A hq (policyBlocks_nonempty hq huN hwide)
  rw [originDescriptor_anchor A hd]
  omega
 theorem minimal_policy_list_survives (A : ℕ → ℝ) {N q a₀ t₀ a b v : ℕ}
    (hq : 0 < q) (hleft : a₀ ≤ b) (hright : v ≤ t₀) (hdepth : a ≤ b) :
    policyDescriptorList A N q b v ⊆ remainingPolicyDescriptors A N q a₀ t₀ a := by
  intro d hd
  exact Finset.mem_filter.mpr ⟨policyDescriptorList_mono A hleft hright hd,
    hdepth.trans_lt (policyDescriptor_anchor_gt_left A hq hd)⟩
 theorem remainingPolicyDescriptors_mono (A : ℕ → ℝ) (N q a₀ t₀ : ℕ) {a p : ℕ} (hap : a ≤ p) :
    remainingPolicyDescriptors A N q a₀ t₀ p ⊆ remainingPolicyDescriptors A N q a₀ t₀ a := by
  intro d hd
  obtain ⟨hd,hp⟩ := Finset.mem_filter.mp hd
  exact Finset.mem_filter.mpr ⟨hd,hap.trans_lt hp⟩
 theorem remainingPolicyDescriptors_card (A : ℕ → ℝ) {N q a₀ t₀ a : ℕ} (hq : 0 < q) :
    (remainingPolicyDescriptors A N q a₀ t₀ a).card ≤ (N+1)^3 :=
  (Finset.card_filter_le _ _).trans (policyDescriptorList_card A hq)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
public structure DirectPolicyWitness (A : ℕ → ℝ) (N q a₀ t₀ a v : ℕ) (sig : ℝ)
    (d : PolicyDescriptor) : Prop where
  mem : d ∈ remainingPolicyDescriptors A N q a₀ t₀ a
  maximal : descriptorLength d = (remainingPolicyDescriptors A N q a₀ t₀ a).sup descriptorLength
  buffer : sourceFarBuffer N (descriptorLength d) sig = descriptorLength d
  direct_depth : v ≤ a+2*descriptorLength d
  anchor_gt : a < descriptorAnchor d
  anchor_lt : descriptorAnchor d < v
  width : descriptorAnchor d+10*q ≤ v
  companion : PolicyDescriptor.parallel (max a (descriptorAnchor d-descriptorLength d))
    (descriptorAnchor d) ∈ remainingPolicyDescriptors A N q a₀ t₀ a
  g_lt : max a (descriptorAnchor d-descriptorLength d) < descriptorAnchor d
  g_slack : ((max a (descriptorAnchor d-descriptorLength d):ℕ):ℝ)-a ≤ sig*N
  frequency_slack : 10*sig*N ≤ (v:ℝ)-descriptorAnchor d
  depth_scale : ((descriptorAnchor d-a:ℕ):ℝ) ≤ (v:ℝ)-descriptorAnchor d+2*sig*N
  length_scale : (descriptorLength d:ℝ) ≤ (v:ℝ)-descriptorAnchor d+2*sig*N
  midpoint : 2*descriptorAnchor d ≤ a+v+2*q
  shrinks : (remainingPolicyDescriptors A N q a₀ t₀ (descriptorAnchor d)).card <
    (remainingPolicyDescriptors A N q a₀ t₀ a).card
  payment : potential A a v (10*q)+height A a (descriptorAnchor d) ≤
    potential A (descriptorAnchor d) v (10*q)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
public inductive BranchState where
  | D (a t i : ℕ)
  | H (a₀ t₀ a t i : ℕ)
  deriving DecidableEq
namespace BranchState
public def start : BranchState → ℕ
  | .D a _ _ | .H _ _ a _ _ => a
public def finish : BranchState → ℕ
  | .D _ t _ | .H _ _ _ t _ => t
public def index : BranchState → ℕ
  | .D _ _ i | .H _ _ _ _ i => i
public def angular : BranchState → ℕ
  | .D .. => 0
  | .H .. => 1
public def Valid (N : ℕ) (sig : ℝ) : BranchState → Prop
  | .D a t _ => a ≤ t ∧ t ≤ N
  | .H a₀ t₀ a t _ => a₀ ≤ a ∧ a ≤ t ∧ t ≤ t₀ ∧ t₀ ≤ N ∧ (t₀:ℝ) ≤ t+sig*N
public noncomputable def descriptors (A : ℕ → ℝ) (N q : ℕ) : BranchState → Finset PolicyDescriptor
  | .D a t _ => policyDescriptorList A N q a t
  | .H a₀ t₀ a _ _ => remainingPolicyDescriptors A N q a₀ t₀ a
public noncomputable def nearDepth (A : ℕ → ℝ) (N q : ℕ) (sig : ℝ) (s : BranchState) : ℕ :=
  s.finish-2*sourceFarBuffer N ((s.descriptors A N q).sup descriptorLength) sig
end BranchState
public inductive BranchLabel where
  | suffix | low | high | near | far | direct
  deriving DecidableEq
public inductive BranchStep (A : ℕ → ℝ) (N q : ℕ) (sig : ℝ) :
    BranchState → BranchLabel → BranchState → Prop where
  | suffix {a t i : ℕ} (wide : a+100*q < t)
      (side : a+t < 2*policyDepth A N q a t) :
      BranchStep A N q sig (.D a t i) .suffix (.D a (policyDepth A N q a t) (i+1))
  | low {a t i v : ℕ} (wide : a+100*q < t)
      (mem : v ∈ Finset.Ioc a t) (gap : sig*N ≤ (t:ℝ)-v) :
      BranchStep A N q sig (.D a t i) .low (.D a v (i+1))
  | high {a t i v : ℕ} (wide : a+100*q < t)
      (side : 2*policyDepth A N q a t ≤ a+t)
      (mem : v ∈ Finset.Ioc a t) (gap : (t:ℝ)-v < sig*N) :
      BranchStep A N q sig (.D a t i) .high (.H a t (policyDepth A N q a t) v i)
  | near {a₀ t₀ a t i : ℕ} (wide : a+100*q < t)
      (side : a < (BranchState.H a₀ t₀ a t i).nearDepth A N q sig) :
      BranchStep A N q sig (.H a₀ t₀ a t i) .near
        (.H a₀ t₀ ((BranchState.H a₀ t₀ a t i).nearDepth A N q sig) t i)
  | far {a₀ t₀ a t i b : ℕ} (wide : a+100*q < t)
      (side : a < (BranchState.H a₀ t₀ a t i).nearDepth A N q sig)
      (mem : b ∈ Finset.Icc (a+9) ((BranchState.H a₀ t₀ a t i).nearDepth A N q sig+6)) :
      BranchStep A N q sig (.H a₀ t₀ a t i) .far (.D b t (i+1))
  | direct {a₀ t₀ a t i : ℕ} {e : PolicyDescriptor} (wide : a+100*q < t)
      (witness : DirectPolicyWitness A N q a₀ t₀ a t sig e) :
      BranchStep A N q sig (.H a₀ t₀ a t i) .direct (.H a₀ t₀ (descriptorAnchor e) t i)
namespace BranchStep
variable {A : ℕ → ℝ} {N q : ℕ} {sig : ℝ}
variable {s u : BranchState} {label : BranchLabel}
end BranchStep
public def ChargedNear (A : ℕ → ℝ) (N q : ℕ) (s u : BranchState) : Prop :=
  u.start+100*q < u.finish ∧ ∃ e ∈ s.descriptors A N q,
    descriptorLength e = (s.descriptors A N q).sup descriptorLength ∧
    s.start < descriptorAnchor e ∧ descriptorAnchor e ≤ u.start
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
public def sourceProductSlot (l : Fin 4) : Fin 2 := ![0,0,1,1] l
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ENNReal NNReal
public noncomputable def finiteEnergyMaximum {ι : Type*} (S : Finset ι) (E : ι → ℝ≥0∞) : ℝ :=
  ((S.sup (fun i => (E i).toNNReal) : ℝ≥0) : ℝ)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal ContDiff
public noncomputable def remainingAngularEnergy
    {ι : Fin 2 → Type} (S : ∀ l, Finset (ι l)) (d : ∀ l, ι l → PolicyDescriptor)
    (k : ∀ l, ι l → ℕ) (Q : Fin 2 → DyadicSquare) (ρ : Fin 2 → Measure Plane)
    (mass : Fin 2 → ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : Fin 2 → Plane → ℂ)
    (M₁ M₂ p v : ℝ) (Ψ : ℝ → ℝ) (row : CellPath × CellPath) : ℝ≥0∞ :=
  sourceAngularH p v Ψ
    (fun z => sourceAngularTransform (ρ 0) ((Q 0).descendant row.1).carrier M₁
      (inheritedCircleSymbol ((S 0).filter (fun c => row.1.length < descriptorAnchor (d 0 c)))
        (d 0) (k 0) (Q 0) (ρ 0) (mass 0) N lam sig J i (h 0)) z.1 z.2)
    (fun z => sourceAngularTransform (ρ 1) ((Q 1).descendant row.2).carrier M₂
      (inheritedCircleSymbol ((S 1).filter (fun c => row.2.length < descriptorAnchor (d 1 c)))
        (d 1) (k 1) (Q 1) (ρ 1) (mass 1) N lam sig J i (h 1)) z.1 z.2)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal ContDiff
public structure AngularStateData where
  Q : DyadicSquare
  ρ : Measure Plane
  mass : ℝ → ℝ
  N : ℕ
  q : ℕ
  a₀ : ℕ
  t₀ : ℕ
  a : ℕ
  v : ℕ
  J : ℕ
  i : ℕ
  lam : ℝ
  sig : ℝ
  X : CellPath
  Y : CellPath
namespace AngularStateData
public noncomputable def profile (d : AngularStateData) (n : ℕ) : ℝ := d.mass n-(n:ℝ)/d.N
public noncomputable def retainedList (d : AngularStateData) (p : ℕ) : Finset PolicyDescriptor :=
  remainingPolicyDescriptors d.profile d.N d.q d.a₀ d.t₀ p
public noncomputable def cellEnergy (d : AngularStateData) (S : Finset PolicyDescriptor)
    (k : Fin 2 → PolicyDescriptor → ℕ) (h : Fin 2 → Plane → ℂ)
    (p : ℕ) (Ψ : ℝ → ℝ) (row : CellPath × CellPath) : ℝ≥0∞ :=
  sourceAngularH p d.v Ψ
    (fun z => sourceAngularTransform d.ρ (d.Q.descendant row.1).carrier
      (((2:ℝ)^d.N)^(-d.mass p))
      (inheritedCircleSymbol S id (k 0) d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i (h 0)) z.1 z.2)
    (fun z => sourceAngularTransform d.ρ (d.Q.descendant row.2).carrier
      (((2:ℝ)^d.N)^(-d.mass p))
      (inheritedCircleSymbol S id (k 1) d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i (h 1)) z.1 z.2)
public noncomputable def energy (d : AngularStateData)
    (k : Fin 2 → PolicyDescriptor → ℕ) (h : Fin 2 → Plane → ℂ) (Ψ : ℝ → ℝ) : ℝ≥0∞ :=
  d.cellEnergy (d.retainedList d.a) k h d.a Ψ (d.X,d.Y)
public noncomputable def childEnergy (d : AngularStateData)
    (k : Fin 2 → PolicyDescriptor → ℕ) (h : Fin 2 → Plane → ℂ)
    (p : ℕ) (Ψ : ℝ → ℝ) : CellPath × CellPath → ℝ≥0∞ :=
  d.cellEnergy (d.retainedList p) k h p Ψ
public noncomputable def children (d : AngularStateData) (p : ℕ) : Finset (CellPath × CellPath) :=
  sourceProductVertices d.Q d.Q d.ρ d.ρ d.X d.Y (p-d.a)
public noncomputable def childMaximum (d : AngularStateData)
    (k : Fin 2 → PolicyDescriptor → ℕ) (h : Fin 2 → Plane → ℂ)
    (p : ℕ) (Ψ : ℝ → ℝ) : ℝ :=
  finiteEnergyMaximum (d.children p) (d.childEnergy k h p Ψ)
end AngularStateData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace AngularStateData
public def successor (d : AngularStateData) (p : ℕ) (row : CellPath × CellPath) : AngularStateData :=
  {d with a := p, X := row.1, Y := row.2}
end AngularStateData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
public noncomputable def angularPairTerm (U V : CellPath → ℂ) (row col : CellPath × CellPath) : ℂ :=
  (U row.1 * conj (U col.1)) * (V row.2 * conj (V col.2))
public noncomputable def angularRestrictedSum (C : Finset (CellPath × CellPath))
    (G : (CellPath × CellPath) → (CellPath × CellPath) → Prop)
    (U V : CellPath → ℂ) : ℂ :=
  ∑ row ∈ C, ∑ col ∈ C, if G row col then angularPairTerm U V row col else 0
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def angularKernelIntegral (a v : ℝ) (Ψ : ℝ → ℝ)
    (F : ℝ × (UnitCircle × UnitCircle) → ℂ) : ℂ :=
  ((2:ℝ)^(2*(v-a))) • ∫ z, F z
    ∂((sourceAngularShellMeasure v Ψ).prod (sourceArcLength.prod sourceArcLength))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
public noncomputable def angularRestrictedKernel (C : Finset (CellPath × CellPath))
    (G : (CellPath × CellPath) → (CellPath × CellPath) → Prop)
    (U V : CellPath → ℝ × UnitCircle → ℂ) (z : ℝ × (UnitCircle × UnitCircle)) : ℂ :=
  angularRestrictedSum C G (fun P => U P (z.1,z.2.1)) (fun Q => V Q (z.1,z.2.2))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def angularCellTransform (Q : DyadicSquare) (ρ : Measure Plane)
    (M : ℝ) (β : Plane → UnitCircle → ℂ) (P : CellPath) (z : ℝ × UnitCircle) : ℂ :=
  sourceAngularTransform ρ (Q.descendant P).carrier M β z.1 z.2
public noncomputable def angularCellContribution (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane)
    (A B : CellPath) (n : ℕ) (a v : ℝ) (Ψ : ℝ → ℝ)
    (Ma₁ Ma₂ Mp₁ Mp₂ : ℝ) (β γ : Plane → UnitCircle → ℂ)
    (G : (CellPath × CellPath) → (CellPath × CellPath) → Prop) : ℂ :=
  ((Mp₁/Ma₁)^2*(Mp₂/Ma₂)^2) • angularKernelIntegral a v Ψ
    (angularRestrictedKernel (sourceProductVertices Q₁ Q₂ ρ ν A B n) G
      (angularCellTransform Q₁ ρ Mp₁ β) (angularCellTransform Q₂ ν Mp₂ γ))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
public noncomputable def angularCellSpatialIntegral (Q₁ Q₂ : DyadicSquare)
    (ρ ν : Measure Plane) (β γ : Plane → UnitCircle → ℂ)
    (row col : CellPath × CellPath) (v : ℝ) (Ψ : ℝ → ℝ) : ℂ :=
  ∫ x, ((2:ℝ)^v)⁻¹ • (∫ r : ℝ, ∫ u, ∫ w, Ψ (r/(2:ℝ)^v) •
    graphFourKernel ![β,β,γ,γ] (fun _ => 1) x r u w
      ∂sourceArcLength ∂sourceArcLength)
    ∂Measure.pi (fun i => (![ρ,ρ,ν,ν] i).restrict
      (![ (Q₁.descendant row.1).carrier, (Q₁.descendant col.1).carrier,
          (Q₂.descendant row.2).carrier, (Q₂.descendant col.2).carrier] i))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
public noncomputable def angularPairCircleIntegral (β : Plane → UnitCircle → ℂ)
    (x y : Plane) (r : ℝ) : ℂ :=
  ∫ u, sourcePlaneWave r u (x-y) * (β x u*conj (β y u)) ∂sourceArcLength
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def angularOriginalSpatialKernel (β γ : Plane → UnitCircle → ℂ)
    (v : ℝ) (Ψ : ℝ → ℝ) (x : Fin 4 → Plane) : ℂ :=
  ((2:ℝ)^v)⁻¹ • (∫ r : ℝ, Ψ (r/(2:ℝ)^v) •
    (angularPairCircleIntegral β (x 0) (x 1) r *
     angularPairCircleIntegral γ (x 2) (x 3) r))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
public def angularLengthLeft : Set (Fin 4 → Plane) :=
  {x | 2*dist (x 2) (x 3) < dist (x 0) (x 1)}
public def angularLengthRight : Set (Fin 4 → Plane) :=
  {x | 2*dist (x 0) (x 1) < dist (x 2) (x 3)}
public def angularLengthComparable : Set (Fin 4 → Plane) :=
  {x | dist (x 0) (x 1) ≤ 2*dist (x 2) (x 3) ∧
    dist (x 2) (x 3) ≤ 2*dist (x 0) (x 1)}
public noncomputable def angularLengthShell (b : ℕ) : Set (Fin 4 → Plane) :=
  angularLengthComparable ∩ {x |
    512*(2:ℝ)^(-(b:ℝ)) < max (dist (x 0) (x 1)) (dist (x 2) (x 3)) ∧
    max (dist (x 0) (x 1)) (dist (x 2) (x 3)) ≤ 1024*(2:ℝ)^(-(b:ℝ))}
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def angularFourCellMeasure (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane)
    (row col : CellPath × CellPath) : Measure (Fin 4 → Plane) :=
  Measure.pi (fun i => (![ρ,ρ,ν,ν] i).restrict
    (![(Q₁.descendant row.1).carrier,(Q₁.descendant col.1).carrier,
       (Q₂.descendant row.2).carrier,(Q₂.descendant col.2).carrier] i))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public instance angularFourCellMeasure_finite (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane)
    [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (row col : CellPath × CellPath) :
    IsFiniteMeasure (angularFourCellMeasure Q₁ Q₂ ρ ν row col) := by
  let ρs : Fin 4 → Measure Plane := ![ρ,ρ,ν,ν]
  let : ∀ i, IsFiniteMeasure (ρs i) := by intro i; fin_cases i <;> dsimp [ρs] <;> infer_instance
  exact inferInstanceAs (IsFiniteMeasure (Measure.pi (fun i => (ρs i).restrict
    (![(Q₁.descendant row.1).carrier,(Q₁.descendant col.1).carrier,
       (Q₂.descendant row.2).carrier,(Q₂.descendant col.2).carrier] i))))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
public def angularSeparated (Q₁ Q₂ : DyadicSquare) (b : ℕ)
    (row col : CellPath × CellPath) : Prop :=
  (100*(2:ℝ)^(-(b:ℝ)) ≤ dist (Q₁.descendant row.1).center (Q₁.descendant col.1).center ∧
    dist (Q₁.descendant row.1).center (Q₁.descendant col.1).center ≤ 2000*(2:ℝ)^(-(b:ℝ))) ∧
  (100*(2:ℝ)^(-(b:ℝ)) ≤ dist (Q₂.descendant row.2).center (Q₂.descendant col.2).center ∧
    dist (Q₂.descendant row.2).center (Q₂.descendant col.2).center ≤ 2000*(2:ℝ)^(-(b:ℝ)))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
public def realBin (w : ℝ) (j : ℤ) : Set ℝ :=
  Set.Ico ((j : ℝ)*w) (((j+1 : ℤ) : ℝ)*w)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped ENNReal
public noncomputable def binL2Norm (μ : Measure ℝ) (w : ℝ) : ℝ≥0∞ :=
  (∑' j : ℤ, (μ (realBin w j))^2)^(1/2 : ℝ)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped ENNReal
public noncomputable def bandOffsets (C : ℝ) : Finset ℤ := Finset.Icc (-(⌈C⌉₊ : ℤ)-2) ((⌈C⌉₊ : ℤ)+2)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped ENNReal
public noncomputable def binKernelWeight (h : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (4/((h:ℝ)+1/2)^2)
public noncomputable def binKernelConstant : ℝ≥0∞ := ∑' h : ℤ, binKernelWeight h
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
public def fourSpatialPairEquiv : (Fin 4 → Plane) ≃ᵐ ((Plane × Plane) × (Plane × Plane)) where
  toFun x := ((x 0,x 1),(x 2,x 3))
  invFun z := ![z.1.1,z.1.2,z.2.1,z.2.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv z := by rcases z with ⟨⟨x,y⟩,⟨u,v⟩⟩; rfl
  measurable_toFun := by
    change Measurable (fun x : Fin 4 → Plane => ((x 0,x 1),(x 2,x 3)))
    fun_prop
  measurable_invFun := by
    rw [measurable_pi_iff]
    intro i
    change Measurable (fun z : (Plane × Plane) × (Plane × Plane) =>
      (![z.1.1,z.1.2,z.2.1,z.2.2] : Fin 4 → Plane) i)
    fin_cases i <;> fun_prop
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
namespace PositiveDistanceData
public noncomputable def fourCells (d e : PositiveDistanceData) : Fin 4 → Measure Plane :=
  ![d.ρ.restrict (d.Q.descendant d.X).carrier,d.ρ.restrict (d.Q.descendant d.Y).carrier,
    e.ρ.restrict (e.Q.descendant e.X).carrier,e.ρ.restrict (e.Q.descendant e.Y).carrier]
public instance fourCells_finite (d e : PositiveDistanceData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ] (i : Fin 4) :
    IsFiniteMeasure (fourCells d e i) := by
  fin_cases i <;> dsimp [fourCells] <;> infer_instance
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def distanceDifferenceKernel (v : ℝ) (x : Fin 4 → Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (1/(1+(2:ℝ)^v*|dist (x 0) (x 1)-dist (x 2) (x 3)|)^2)
public def fourPairGood (G H : Set (Plane × Plane)) : Set (Fin 4 → Plane) :=
  fourSpatialPairEquiv ⁻¹' (G ×ˢ H)
namespace PositiveDistanceData
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff SchwartzMap
public noncomputable def radialPhaseIntegral (f : ℝ → ℂ) (xi : ℝ) : ℂ :=
  ∫ s : ℝ, Complex.exp (Complex.I*(xi:ℂ)*(s:ℂ))*f s
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff Topology
public noncomputable def radialStationaryProfile (Ψ : ℝ → ℝ) (p : ℝ) (s : ℝ) : ℂ :=
  (Ψ s * s^p : ℝ)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
public noncomputable def normalizedStationaryJet (j : ℕ) (f : ℝ → ℂ) (θ Λ : ℝ) : ℂ :=
  ((Λ⁻¹:ℝ):ℂ)^j * directStationaryOperator j f θ
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff ComplexConjugate
public noncomputable def signedStationaryJet (plus : Bool) (j : ℕ) (f : ℝ → ℂ) (θ Λ : ℝ) : ℂ :=
  if plus then normalizedStationaryJet j f θ Λ else
    conj (normalizedStationaryJet j (fun t => conj (f (t+Real.pi))) θ Λ)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def signedStationaryRadialCoefficient (Ψ : ℝ → ℝ) (plus₁ plus₂ : Bool)
    (j k : ℕ) (f g : ℝ → ℂ) (θ φ A B : ℝ) (s : ℝ) : ℂ :=
  (((A^(-1/2:ℝ)*B^(-1/2:ℝ):ℝ):ℂ) *
    (signedStationaryJet plus₁ j f θ A * signedStationaryJet plus₂ k g φ B)) *
      radialStationaryProfile Ψ (-((j:ℝ)+(k:ℝ)+1)) s
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff ComplexConjugate
public noncomputable def stationarySign (plus : Bool) : ℝ := if plus then 1 else -1
public noncomputable def signedStationaryTerm (plus : Bool) (j : ℕ) (f : ℝ → ℂ) (Λ : ℝ) : ℂ :=
  Complex.exp (Complex.I*((stationarySign plus*Λ:ℝ):ℂ)) *
    ((Λ^(-1/2:ℝ):ℝ):ℂ) * signedStationaryJet plus j f 0 Λ
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def stationarySignedIndices (n : ℕ) : Finset (Bool × ℕ) :=
  Finset.univ ×ˢ Finset.range (n+1)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
public noncomputable def angularPairAngle (x y : Plane) : ℝ :=
  sourceAngle (sourceRadialUnit y x)
public noncomputable def angularPairStationary (β : Plane → UnitCircle → ℂ)
    (n : ℕ) (x y : Plane) (r : ℝ) : ℂ :=
  fullCircleStationaryExpansion (r*‖x-y‖)
    (fun t => β x (sourceUnitDirection (t+angularPairAngle x y))*
      conj (β y (sourceUnitDirection (t+angularPairAngle x y)))) n
public noncomputable def angularStationarySpatialKernel (β γ : Plane → UnitCircle → ℂ)
    (n : ℕ) (v : ℝ) (Ψ : ℝ → ℝ) (x : Fin 4 → Plane) : ℂ :=
  ((2:ℝ)^v)⁻¹ • (∫ r : ℝ, Ψ (r/(2:ℝ)^v) •
    (angularPairStationary β n (x 0) (x 1) r * angularPairStationary γ n (x 2) (x 3) r))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
namespace PositiveDistanceData
public abbrev atCells (d : PositiveDistanceData) (X Y : CellPath) : PositiveDistanceData :=
  {d with X := X, Y := Y}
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
public noncomputable def separatedMaximum (d e : PositiveDistanceData)
    (C : Finset (CellPath × CellPath)) (b : ℕ) : ℝ≥0∞ :=
  ((C ×ˢ C).filter (fun z => angularSeparated d.Q e.Q b z.1 z.2)).sup
    (fun z => max (d.atCells z.1.1 z.2.1).coincidence (e.atCells z.1.2 z.2.2).coincidence)
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def angularComparableFarContribution (Q₁ Q₂ : DyadicSquare)
    (ρ ν : Measure Plane) (A B : CellPath) (a d : ℕ) (v Ma₁ Ma₂ : ℝ)
    (F : (Fin 4 → Plane) → ℂ) : ℂ :=
  (((2:ℝ)^(2*(v-a)))/(Ma₁^2*Ma₂^2)) •
    ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B d,
      ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B d,
        if ¬ angularNear Q₁ Q₂ (a+d) row col then
          ∫ x in angularLengthComparable, F x ∂angularFourCellMeasure Q₁ Q₂ ρ ν row col
        else 0
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def singleStationaryRadialCoefficient (Ψ : ℝ → ℝ) (plus : Bool)
    (j : ℕ) (f : ℝ → ℂ) (θ A : ℝ) (s : ℝ) : ℂ :=
  (((A^(-1/2:ℝ):ℝ):ℂ) * signedStationaryJet plus j f θ A) *
    radialStationaryProfile Ψ (-((j:ℝ)+1/2)) s
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
public noncomputable def angularSingleStationaryKernel (β γ : Plane → UnitCircle → ℂ)
    (n : ℕ) (v : ℝ) (Ψ : ℝ → ℝ) (x : Fin 4 → Plane) : ℂ :=
  ((2:ℝ)^v)⁻¹ • (∫ r : ℝ, Ψ (r/(2:ℝ)^v) •
    (angularPairStationary β n (x 0) (x 1) r *
      angularPairCircleIntegral γ (x 2) (x 3) r))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def angularNoncomparableFarContribution (Q₁ Q₂ : DyadicSquare)
    (ρ ν : Measure Plane) (A B : CellPath) (a d : ℕ) (v Ma₁ Ma₂ : ℝ)
    (F : (Fin 4 → Plane) → ℂ) : ℂ :=
  (((2:ℝ)^(2*(v-a)))/(Ma₁^2*Ma₂^2)) •
    ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B d,
      ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B d,
        if ¬ angularNear Q₁ Q₂ (a+d) row col then
          ∫ x in (angularLengthLeft ∪ angularLengthRight), F x ∂angularFourCellMeasure Q₁ Q₂ ρ ν row col
        else 0
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace AngularStateData
public noncomputable def contribution (d : AngularStateData)
    (k : Fin 2 → PolicyDescriptor → ℕ) (h : Fin 2 → Plane → ℂ) (p : ℕ) (Ψ : ℝ → ℝ)
    (rel : (CellPath × CellPath) → (CellPath × CellPath) → Prop) : ℂ :=
  angularCellContribution d.Q d.Q d.ρ d.ρ d.X d.Y (p-d.a) d.a d.v Ψ
    (((2:ℝ)^d.N)^(-d.mass d.a)) (((2:ℝ)^d.N)^(-d.mass d.a))
    (((2:ℝ)^d.N)^(-d.mass p)) (((2:ℝ)^d.N)^(-d.mass p))
    (inheritedCircleSymbol (d.retainedList d.a) id (k 0) d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i (h 0))
    (inheritedCircleSymbol (d.retainedList d.a) id (k 1) d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i (h 1)) rel
public noncomputable def nearContribution (d : AngularStateData)
    (k : Fin 2 → PolicyDescriptor → ℕ) (h : Fin 2 → Plane → ℂ) (p : ℕ) (Ψ : ℝ → ℝ) : ℂ :=
  d.contribution k h p Ψ (angularNear d.Q d.Q p)
public noncomputable def farContribution (d : AngularStateData)
    (k : Fin 2 → PolicyDescriptor → ℕ) (h : Fin 2 → Plane → ℂ) (p : ℕ) (Ψ : ℝ → ℝ) : ℂ :=
  d.contribution k h p Ψ (fun row col => ¬ angularNear d.Q d.Q p row col)
public def distanceSuccessor (d : AngularStateData) (b : ℕ) : PositiveDistanceData :=
  ⟨d.Q,d.ρ,d.mass,d.N,d.q,b,d.v,d.lam,d.sig,d.J,d.i+1,[],[]⟩
public noncomputable def farDistanceMaximum (d : AngularStateData) (b : ℕ) : ℝ≥0∞ :=
  (d.distanceSuccessor b).separatedMaximum (d.distanceSuccessor b) (d.children b) b
public noncomputable def farSum (d : AngularStateData) (p : ℕ) : ℝ :=
  ∑ b ∈ Finset.Icc (d.a+9) (p+5),
    ((2:ℝ)^d.N)^(-2*(d.profile b-d.profile d.a)+4000*(d.lam+d.sig)) *
      (d.farDistanceMaximum b).toReal
end AngularStateData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
namespace PositiveDistanceData
public noncomputable def policyCellEnergy (d : PositiveDistanceData)
    (S : Finset PolicyDescriptor) (k : Fin 2 → PolicyDescriptor → ℕ)
    (h : Fin 2 → Plane → ℂ) (p : ℕ) (v : ℝ) (Ψ : ℝ → ℝ)
    (row : CellPath × CellPath) : ℝ≥0∞ :=
  sourceAngularH p v Ψ
    (fun z => sourceAngularTransform d.ρ (d.Q.descendant row.1).carrier
      (((2:ℝ)^d.N)^(-d.mass p))
      (inheritedCircleSymbol S id (k 0) d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i (h 0)) z.1 z.2)
    (fun z => sourceAngularTransform d.ρ (d.Q.descendant row.2).carrier
      (((2:ℝ)^d.N)^(-d.mass p))
      (inheritedCircleSymbol S id (k 1) d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i (h 1)) z.1 z.2)
public noncomputable def prefixRemainingList (d : PositiveDistanceData) (p : ℕ) : Finset PolicyDescriptor :=
  remainingPolicyDescriptors (fun n => d.mass n-(n:ℝ)/d.N) d.N d.q d.a d.t p
public noncomputable def prefixEnergyBound (d : PositiveDistanceData) (K p : ℕ) (W : ℝ) : ℝ :=
  let C := (symbolDerivativeConstant K^K)*d.ρ.real univ/(((2:ℝ)^d.N)^(-d.mass p))
  (2:ℝ)^(2*((d.t:ℝ)-p))*((C^2*sourceArcLength.real univ)*(C^2*sourceArcLength.real univ))*(4*W)
public noncomputable def prefixSuccessorEnergies (d : PositiveDistanceData) (K p : ℕ)
    (Ψ : ℝ → ℝ) : Set ℝ :=
  insert 0 {E | ∃ v ∈ Finset.Ioc d.a d.t, (d.t:ℝ)-d.sig*d.N < (v:ℝ) ∧
    ∃ row ∈ sourceProductVertices d.Q d.Q d.ρ d.ρ d.X d.Y (p-d.a),
    ∃ k : Fin 2 → PolicyDescriptor → ℕ,
      (∀ l, ∑ b ∈ d.prefixRemainingList p, k l b ≤ K) ∧
    ∃ h : Fin 2 → Plane → ℂ, (∀ l, Measurable (h l)) ∧
      (∀ l x, ‖h l x‖ ≤ 1) ∧
      E = (d.policyCellEnergy (d.prefixRemainingList p) k h p v Ψ row).toReal}
public noncomputable def prefixSuccessorSupremum (d : PositiveDistanceData) (K p : ℕ)
    (Ψ : ℝ → ℝ) : ℝ := sSup (d.prefixSuccessorEnergies K p Ψ)
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
public noncomputable def distanceBinIntegrand (ρ ν : Measure Plane) (X Y : Set Plane)
    (M₁ M₂ : ℝ) (b₁ b₂ : Plane → UnitCircle → ℂ) (axis : ℝ) (n j : ℕ)
    (z : ℝ × UnitCircle) : ℂ :=
  (sourceConeCircle axis z.2 * rotatedBinSelection n {j} axis z.2) *
    sourceAngularTransform ρ X M₁ b₁ z.1 z.2 *
      conj (sourceAngularTransform ν Y M₂ b₂ z.1 z.2)
public noncomputable def sourceParentActiveLabels (N : ℕ) (sig t : ℝ)
    (X Y : DyadicSquare) (A B : CellPath) : Finset ℕ :=
  Finset.range (angularBinCount (graphUncappedAngularScale N sig t)) \
    inactiveAngularLabels (angularBinCount (graphUncappedAngularScale N sig t))
      (sourceCenteredCellDirection X Y (X.descendant A) (Y.descendant B))
      (3*graphUncappedAngularScale N sig t)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public abbrev ParentDistanceBinLabel := Σ _ : CellPath × CellPath, ℕ
public noncomputable def sourceParentBinLabels (N : ℕ) (sig t : ℝ) (X Y : DyadicSquare)
    (ρ ν : Measure Plane) (n : ℕ) : Finset ParentDistanceBinLabel :=
  ((occupiedAnchorPaths X ρ n) ×ˢ (occupiedAnchorPaths Y ν n)).sigma
    (fun AB => sourceParentActiveLabels N sig t X Y AB.1 AB.2)
public noncomputable def sourceParentBinIntegrand (N : ℕ) (sig t : ℝ) (X Y : DyadicSquare)
    (ρ ν : Measure Plane) (M₁ M₂ : ℝ) (b₁ b₂ : Plane → UnitCircle → ℂ)
    (e : ParentDistanceBinLabel) : ℝ × UnitCircle → ℂ :=
  distanceBinIntegrand ρ ν (X.descendant e.1.1).carrier (Y.descendant e.1.2).carrier
    M₁ M₂ b₁ b₂ (sourceParentAxis X Y) (angularBinCount (graphUncappedAngularScale N sig t)) e.2
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def sourceParentGraphTerm (N : ℕ) (sig t v : ℝ) (X Y : DyadicSquare)
    (ρ ν : Measure Plane) (M₁ M₂ : ℝ) (b₁ b₂ : Plane → UnitCircle → ℂ)
    (Ψ : ℝ → ℝ) (e f : ParentDistanceBinLabel) : ℂ :=
  graphOriginalTerm ![ρ,ν,ν,ρ]
    ![(X.descendant e.1.1).carrier,(Y.descendant e.1.2).carrier,
      (Y.descendant f.1.2).carrier,(X.descendant f.1.1).carrier]
    ![M₁,M₂,M₂,M₁] ![b₁,b₂,b₂,b₁] true true (sourceParentAxis X Y)
    (graphUncappedAngularScale N sig t) v e.2 f.2 Ψ
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public def sourceParentGraphIndex (A B : CellPath) (ef : ParentDistanceBinLabel × ParentDistanceBinLabel) :
    GraphNonedgeIndex :=
  (((A++ef.1.1.1,B++ef.1.1.2),(B++ef.2.1.2,A++ef.2.1.1)),((ef.1.2,ef.2.2),true))
public noncomputable def sourceParentGraphIndices (N : ℕ) (sig t : ℝ) (X Y : DyadicSquare)
    (ρ ν : Measure Plane) (n : ℕ) (A B : CellPath) : Finset GraphNonedgeIndex := by
  classical
  exact ((sourceParentBinLabels N sig t X Y ρ ν n) ×ˢ
    (sourceParentBinLabels N sig t X Y ρ ν n)).image (sourceParentGraphIndex A B)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
public def sourceDistanceSlot (l : Fin 4) : Fin 2 := ![0,1,1,0] l
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
public def RotatedAngularLabelEligible (ρ : Measure Plane) (X : Set Plane)
    (b : Plane → UnitCircle → ℂ) (n j : ℕ) (axis : ℝ) : Prop :=
  AngularLabelEligible ρ X (fun x u => b x (sourceCircleRotate axis u)) n j
public def SourceParentBinEligible (N : ℕ) (sig t : ℝ) (X Y : DyadicSquare)
    (ρ ν : Measure Plane) (b₁ b₂ : Plane → UnitCircle → ℂ) (e : ParentDistanceBinLabel) : Prop :=
  RotatedAngularLabelEligible ρ (X.descendant e.1.1).carrier b₁
    (angularBinCount (graphUncappedAngularScale N sig t)) e.2 (sourceParentAxis X Y) ∧
  RotatedAngularLabelEligible ν (Y.descendant e.1.2).carrier b₂
    (angularBinCount (graphUncappedAngularScale N sig t)) e.2 (sourceParentAxis X Y)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def distancePairCells (Q₁ Q₂ : DyadicSquare) (row col : CellPath × CellPath) :
    Fin 4 → DyadicSquare :=
  ![Q₁.descendant row.1,Q₂.descendant col.1,Q₂.descendant row.2,Q₁.descendant col.2]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public def distanceSlotBin (j k : ℕ) (l : Fin 4) : ℕ := ![j,j,k,k] l
public def GraphDistanceIndexEligible (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane)
    (β γ : Plane → UnitCircle → ℂ) (m : ℕ) (axis : ℝ) (e : GraphNonedgeIndex) : Prop :=
  ∀ l : Fin 4, RotatedAngularLabelEligible (![ρ,ν,ν,ρ] l)
    (graphQuadCells ![Q₁,Q₂,Q₂,Q₁] e.1 l).carrier (![β,γ,γ,β] l)
    m (distanceSlotBin e.2.1.1 e.2.1.2 l) axis
public noncomputable def graphDistanceEligibleIndices (I : Finset GraphNonedgeIndex)
    (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane) (β γ : Plane → UnitCircle → ℂ)
    (m : ℕ) (axis : ℝ) : Finset GraphNonedgeIndex := by
  classical
  exact I.filter (GraphDistanceIndexEligible Q₁ Q₂ ρ ν β γ m axis)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public def distanceMatrixIndex (row col : CellPath × CellPath) (j b : ℕ) (plus : Bool) : GraphNonedgeIndex :=
  (((row.1,col.1),(row.2,col.2)),((j,b),plus))
public noncomputable def distanceMatrixNeighbors (I : Finset GraphNonedgeIndex) (p j b : ℕ)
    (plus reverse : Bool) (row : CellPath × CellPath) : Finset (CellPath × CellPath) := by
  classical
  exact ((dyadicPaths p) ×ˢ (dyadicPaths p)).filter (fun col =>
    (if reverse then distanceMatrixIndex col row j b plus else distanceMatrixIndex row col j b plus) ∈ I)
public noncomputable def sourceRetainedDistanceIndices
    (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane) (β γ : Plane → UnitCircle → ℂ)
    (A B : CellPath) (a n N : ℕ) (sig t θ : ℝ)
    (rep : (ℕ × ℕ) × Bool → UnitCircle × UnitCircle) : Finset GraphNonedgeIndex :=
  graphDistanceEligibleIndices (graphRetainedIndices
    (sourceParentGraphIndices N sig t (Q₁.descendant A) (Q₂.descendant B) ρ ν n A B)
    N sig (a+n) true ![Q₁,Q₂,Q₂,Q₁] rep)
    Q₁ Q₂ ρ ν β γ (angularBinCount θ) (sourceParentAxis (Q₁.descendant A) (Q₂.descendant B))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def activeDistanceMatrixNeighbors (I : Finset GraphNonedgeIndex)
    (p j b : ℕ) (θ axis : ℝ) (plus reverse : Bool) (row : CellPath × CellPath) :
    Finset (CellPath × CellPath) := by
  classical
  exact if (tsupport (graphSourceWeight true plus axis (angularBinCount θ) j b)).Nonempty
    then distanceMatrixNeighbors I p j b plus reverse row else ∅
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def graphSupportedDistanceIndices (I : Finset GraphNonedgeIndex) (θ axis : ℝ) :
    Finset GraphNonedgeIndex := by
  classical
  exact I.filter (fun e => (tsupport (graphSourceWeight true e.2.2 axis
    (angularBinCount θ) e.2.1.1 e.2.1.2)).Nonempty)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace PositiveDistanceData
public noncomputable def policyParentEnergy (d : PositiveDistanceData)
    (k : Fin 2 → PolicyDescriptor → ℕ) (h : Fin 2 → Plane → ℂ)
    (v : ℝ) (Ψ : ℝ → ℝ) : ℝ≥0∞ :=
  sourceParentHF d.a v Ψ (d.Q.descendant d.X) (d.Q.descendant d.Y) d.ρ d.ρ
    d.levelMass d.levelMass
    (inheritedCircleSymbol d.inverseDescriptorList id (k 0) d.Q d.ρ d.mass
      d.N d.lam d.sig d.J d.i (h 0))
    (inheritedCircleSymbol d.inverseDescriptorList id (k 1) d.Q d.ρ d.mass
      d.N d.lam d.sig d.J d.i (h 1))
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
namespace PositiveDistanceData
public noncomputable def normalizedHighShellF (d : PositiveDistanceData) (n : ℕ) (v r : ℝ) : ℂ :=
  (d.levelMass^(-2:ℤ):ℝ) • ∫ z, d.normalizedHighShellKernel n v r
    (sourceConeCircle (sourceParentAxis (d.Q.descendant d.X) (d.Q.descendant d.Y))) z ∂d.cellPair
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
namespace PositiveDistanceData
public noncomputable def inverseDistanceEndpointKernel (d : PositiveDistanceData) (j : ℕ)
    (k : PairMaskIndex → ℕ) (r : ℝ) (z : Plane × Plane) : ℂ :=
  ((((dist z.1 z.2/(2:ℝ)^(-(d.a:ℝ)))⁻¹)^j:ℝ):ℂ) *
    sourceDistanceKernel
      (sourceConeCircle (sourceParentAxis (d.Q.descendant d.X) (d.Q.descendant d.Y)))
      (d.inverseEndpointSymbol k 0) (d.inverseEndpointSymbol k 1) r z.1 z.2
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace PositiveDistanceData
public noncomputable def inversePhasedForm (d : PositiveDistanceData)
    (k : PairMaskIndex → ℕ) (ξ : Plane) : ℝ → ℂ :=
  sourceParentDistanceF (d.Q.descendant d.X) (d.Q.descendant d.Y)
    d.ρ d.ρ d.levelMass d.levelMass
    (spatialPhasedSymbol ((2:ℝ)^(-(d.a:ℝ))) ξ (d.inverseEndpointSymbol k 0))
    (spatialPhasedSymbol ((2:ℝ)^(-(d.a:ℝ))) ξ (d.inverseEndpointSymbol k 1))
public noncomputable def inverseSpatialMixture (d : PositiveDistanceData) (j : ℕ)
    (k : PairMaskIndex → ℕ) (r : ℝ) : ℂ :=
  ∫ ξ, spatialFourierCoeff 96 2004 (by norm_num) (by norm_num) j ξ * d.inversePhasedForm k ξ r
public noncomputable def inversePhasedBound (d : PositiveDistanceData) (j : ℕ) : ℝ :=
  (1*(symbolDerivativeConstant (2*j)^(2*j))*(symbolDerivativeConstant (2*j)^(2*j))*
    sourceArcLength.real univ) * ((d.ρ (d.Q.descendant d.X).carrier).toReal/d.levelMass)*
    ((d.ρ (d.Q.descendant d.Y).carrier).toReal/d.levelMass)
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
public noncomputable def spatialLeibnizCost (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) (A : ℕ → ℝ) (N q a t : ℕ) : ℝ :=
  spatialFourierCost δ L hδ hL j *
    (((inverseLeibnizTerms j (pairMaskIndices (policyDescriptorList A N q a t))).map
      (fun b => ‖b.1‖)).sum * (2:ℝ)^j)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
namespace PositiveDistanceData
public noncomputable def inverseOrderForm (d : PositiveDistanceData) (j : ℕ) (v r : ℝ) : ℂ :=
  ((inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList)).map (fun b =>
    d.absorbedInverseCoefficient j v b*d.inverseSpatialMixture j b.2 r)).sum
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
public noncomputable def inversePhasedHF (d : PositiveDistanceData) (v : ℝ) (Ψ : ℝ → ℝ)
    (k : PairMaskIndex → ℕ) (ξ : Plane) : ℝ≥0∞ :=
  sourceParentHF d.a v Ψ (d.Q.descendant d.X) (d.Q.descendant d.Y)
    d.ρ d.ρ d.levelMass d.levelMass
    (spatialPhasedSymbol ((2:ℝ)^(-(d.a:ℝ))) ξ (d.inverseEndpointSymbol k 0))
    (spatialPhasedSymbol ((2:ℝ)^(-(d.a:ℝ))) ξ (d.inverseEndpointSymbol k 1))
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace PositiveDistanceData
public noncomputable def inverseShellEnergies (d : PositiveDistanceData) (n : ℕ)
    (v : ℝ) (Ψ : ℝ → ℝ) : Set ℝ :=
  insert 0 {h | ∃ j ∈ Finset.range (n+1),
    ∃ b ∈ inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList),
    ∃ ξ, h = (d.inversePhasedHF v Ψ b.2 ξ).toReal}
public noncomputable def inverseShellSupremum (d : PositiveDistanceData) (n : ℕ)
    (v : ℝ) (Ψ : ℝ → ℝ) : ℝ := sSup (d.inverseShellEnergies n v Ψ)
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def distanceSincKernel (u s : ℝ) : ℝ := (Real.sinc (u*s))^2
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory ComplexConjugate
public noncomputable def distanceDifferenceMeasure (μ : Measure ℝ) : Measure ℝ :=
  (μ.prod μ).map (fun z : ℝ × ℝ => z.1-z.2)
public instance distanceDifferenceMeasure_finite (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (distanceDifferenceMeasure μ) := by
  unfold distanceDifferenceMeasure
  infer_instance
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def distanceFrequencyBox (u : ℝ) : Measure ℝ := volume.restrict (Ioc (-u) u)
public instance distanceFrequencyBox_finite (u : ℝ) : IsFiniteMeasure (distanceFrequencyBox u) := by
  unfold distanceFrequencyBox
  infer_instance
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace PositiveDistanceData
public noncomputable def prefixLowDepths (d : PositiveDistanceData) : Finset ℕ :=
  (Finset.Ioc d.a d.t).filter fun v => (v:ℝ) ≤ (d.t:ℝ)-d.sig*d.N
public noncomputable def prefixLowMaximum (d : PositiveDistanceData) : ℝ :=
  finiteEnergyMaximum d.prefixLowDepths
    (fun v => ({d with t := v,i := d.i+1} : PositiveDistanceData).coincidence)
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace PositiveDistanceData
public noncomputable def suffixRectangles (d : PositiveDistanceData) (p : ℕ) : Finset (CellPath × CellPath) :=
  (projectionTestCells d.Q d.ρ d.a p d.X).product (projectionTestCells d.Q d.ρ d.a p d.Y)
public noncomputable def suffixRetained (d : PositiveDistanceData) (p : ℕ) : Finset (CellPath × CellPath) := by
  classical
  exact (d.suffixRectangles p).filter fun c =>
    ∃ x ∈ (d.Q.descendant c.1).carrier, ∃ y ∈ (d.Q.descendant c.2).carrier, (x,y) ∈ d.good
public abbrev suffixData (d : PositiveDistanceData) (c : CellPath × CellPath) : PositiveDistanceData :=
  {d with X := c.1,Y := c.2}
public noncomputable def suffixFullDistance (d : PositiveDistanceData) (c : CellPath × CellPath) : Measure ℝ :=
  Measure.map (fun z : Plane × Plane => dist z.1 z.2) (d.suffixData c).cellPair
public instance suffixFullDistance_finite (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (c : CellPath × CellPath) : IsFiniteMeasure (d.suffixFullDistance c) := by
  unfold suffixFullDistance
  infer_instance
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
namespace AngularStateData
public def branchState (d : AngularStateData) : BranchState := .H d.a₀ d.t₀ d.a d.v d.i
end AngularStateData
namespace PositiveDistanceData
public def branchState (d : PositiveDistanceData) : BranchState := .D d.a d.t d.i
public noncomputable def branchProfile (d : PositiveDistanceData) (n : ℕ) : ℝ := d.mass n-(n:ℝ)/d.N
public def angularSuccessor (d : PositiveDistanceData) (p v : ℕ) (row : CellPath × CellPath) : AngularStateData :=
  ⟨d.Q,d.ρ,d.mass,d.N,d.q,d.a,d.t,p,v,d.J,d.i,d.lam,d.sig,row.1,row.2⟩
end PositiveDistanceData
namespace AngularStateData
end AngularStateData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
public def branchCount (label : ℕ → BranchLabel) (n : ℕ) (kind : BranchLabel) : ℕ :=
  ∑ j ∈ Finset.range n, if label j = kind then 1 else 0
public structure PolicyBranch (A : ℕ → ℝ) (N q : ℕ) (sig : ℝ) (n : ℕ) where
  state : ℕ → BranchState
  label : ℕ → BranchLabel
  valid : ∀ j ≤ n, (state j).Valid N sig
  step : ∀ j < n, BranchStep A N q sig (state j) (label j) (state (j+1))
namespace PolicyBranch
variable {A : ℕ → ℝ} {N q n : ℕ} {sig : ℝ}
public def initialSegment (b : PolicyBranch A N q sig n) (m : ℕ) (hm : m ≤ n) : PolicyBranch A N q sig m :=
  ⟨b.state,b.label,fun j hj => b.valid j (hj.trans hm),fun j hj => b.step j (hj.trans_le hm)⟩
public noncomputable def chargedNear (b : PolicyBranch A N q sig n) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun j => b.label j = .near ∧ ChargedNear A N q (b.state j) (b.state (j+1))
public noncomputable def charges (b : PolicyBranch A N q sig n) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun j => b.label j = .high ∨ b.label j = .direct ∨
    b.label j = .near ∧ ChargedNear A N q (b.state j) (b.state (j+1))
end PolicyBranch
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
public def branchNonlowCount (label : ℕ → BranchLabel) (n : ℕ) : ℕ :=
  branchCount label n .high + branchCount label n .direct + branchCount label n .near +
    branchCount label n .far + branchCount label n .suffix
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
namespace PolicyBranch
variable {A : ℕ → ℝ} {N q n : ℕ} {sig : ℝ}
public def extend (b : PolicyBranch A N q sig n) {u : BranchState} {l : BranchLabel}
    (hu : u.Valid N sig) (hstep : BranchStep A N q sig (b.state n) l u) :
    PolicyBranch A N q sig (n+1) where
  state j := if j ≤ n then b.state j else u
  label j := if j < n then b.label j else l
  valid j hj := by
    split_ifs with h
    · exact b.valid j h
    · exact hu
  step j hj := by
    by_cases h : j < n
    · simpa only [if_pos h, if_pos (show j ≤ n by omega),
        if_pos (show j+1 ≤ n by omega)] using b.step j h
    · have he : j = n := by omega
      subst j
      simpa using hstep
@[simp] theorem extend_state_le (b : PolicyBranch A N q sig n)
    {u : BranchState} {l : BranchLabel} (hu : u.Valid N sig)
    (hstep : BranchStep A N q sig (b.state n) l u) {j : ℕ} (hj : j ≤ n) :
    (b.extend hu hstep).state j = b.state j := if_pos hj
@[simp] theorem extend_label_lt (b : PolicyBranch A N q sig n)
    {u : BranchState} {l : BranchLabel} (hu : u.Valid N sig)
    (hstep : BranchStep A N q sig (b.state n) l u) {j : ℕ} (hj : j < n) :
    (b.extend hu hstep).label j = b.label j := if_pos hj
@[simp] theorem extend_last_state (b : PolicyBranch A N q sig n)
    {u : BranchState} {l : BranchLabel} (hu : u.Valid N sig)
    (hstep : BranchStep A N q sig (b.state n) l u) :
    (b.extend hu hstep).state (n+1) = u := if_neg (by omega)
@[simp] theorem extend_last_label (b : PolicyBranch A N q sig n)
    {u : BranchState} {l : BranchLabel} (hu : u.Valid N sig)
    (hstep : BranchStep A N q sig (b.state n) l u) :
    (b.extend hu hstep).label n = l := if_neg (Nat.lt_irrefl n)
end PolicyBranch
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
namespace PositiveDistanceData
public def RecursiveCells (d : PositiveDistanceData) : Prop :=
  d.X.length = d.a ∧ d.Y.length = d.a ∧
  100*(2:ℝ)^(-(d.a:ℝ)) ≤ dist (d.Q.descendant d.X).center (d.Q.descendant d.Y).center ∧
  dist (d.Q.descendant d.X).center (d.Q.descendant d.Y).center ≤ 2000*(2:ℝ)^(-(d.a:ℝ))
end PositiveDistanceData
namespace AngularStateData
end AngularStateData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
public noncomputable def branchCost (A : ℕ → ℝ) (s : BranchState) : BranchLabel → BranchState → ℝ
  | .suffix, u => A u.finish-intervalMin A u.finish s.finish
  | .high, u | .direct, u => height A s.start u.start
  | _, _ => 0
public def DiscreteProfileLipschitz (A : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ i ≤ N, ∀ j ≤ N, |A i-A j| ≤ |(i:ℝ)-j|/(N:ℝ)
namespace PolicyBranch
variable {A : ℕ → ℝ} {N q n : ℕ} {sig : ℝ}
end PolicyBranch
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
public noncomputable def branchExponent (A : ℕ → ℝ) (lam sig eps : ℝ)
    (s : BranchState) (label : BranchLabel) (u : BranchState) : ℝ :=
  -2*(A u.start-A s.start)+branchCost A s label u+
    (if label = .low then 0 else 4000*(lam+sig))+eps
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
public structure RecursiveEnvironment where
  Q : DyadicSquare
  ρ : Measure Plane
  mass : ℝ → ℝ
  N : ℕ
  q : ℕ
  J : ℕ
  lam : ℝ
  sig : ℝ
namespace RecursiveEnvironment
public noncomputable def profile (e : RecursiveEnvironment) (n : ℕ) : ℝ := e.mass n-(n:ℝ)/e.N
public def distanceData (e : RecursiveEnvironment) (a t i : ℕ) (X Y : CellPath) : PositiveDistanceData :=
  ⟨e.Q,e.ρ,e.mass,e.N,e.q,a,t,e.lam,e.sig,e.J,i,X,Y⟩
public def angularData (e : RecursiveEnvironment) (a₀ t₀ a v i : ℕ) (X Y : CellPath) : AngularStateData :=
  ⟨e.Q,e.ρ,e.mass,e.N,e.q,a₀,t₀,a,v,e.J,i,e.lam,e.sig,X,Y⟩
public def energies (e : RecursiveEnvironment) (K : ℕ) (Ψ : ℝ → ℝ) : BranchState → ℝ → Prop
  | .D a t i, x => ∃ X Y : CellPath,
      (e.distanceData a t i X Y).RecursiveCells ∧
      x = (e.distanceData a t i X Y).coincidence.toReal
  | .H a₀ t₀ a v i, x => ∃ X Y : CellPath, X.length = a ∧ Y.length = a ∧
      ∃ k : Fin 2 → PolicyDescriptor → ℕ,
        (∀ l, ∑ b ∈ (e.angularData a₀ t₀ a v i X Y).retainedList a, k l b ≤ K) ∧
      ∃ h : Fin 2 → Plane → ℂ, (∀ l, Measurable (h l)) ∧
        (∀ l y, ‖h l y‖ ≤ 1) ∧ x = ((e.angularData a₀ t₀ a v i X Y).energy k h Ψ).toReal
end RecursiveEnvironment
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
namespace PolicyBranch
variable {A : ℕ → ℝ} {N q n : ℕ} {sig : ℝ}
public noncomputable def exponentSum (b : PolicyBranch A N q sig n) (lam eps : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, branchExponent A lam sig eps (b.state j) (b.label j) (b.state (j+1))
public noncomputable def weight (b : PolicyBranch A N q sig n) (lam eps : ℝ) : ℝ :=
  ((2:ℝ)^N)^(b.exponentSum lam eps)
end PolicyBranch
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace RecursiveEnvironment
public noncomputable def endpointTransform (e : RecursiveEnvironment) (c : ℕ) (X : CellPath)
    (k : PolicyDescriptor → ℕ) (h : Plane → ℂ) (z : ℝ × UnitCircle) : ℂ :=
  sourceAngularTransform e.ρ (e.Q.descendant X).carrier (((2:ℝ)^e.N)^(-e.mass c))
    (inheritedCircleSymbol ((e.angularData c e.N c e.N 0 X X).retainedList c) id k
      e.Q e.ρ e.mass e.N e.lam e.sig e.J 0 h) z.1 z.2
end RecursiveEnvironment
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ENNReal
public noncomputable def outerChildEnergy (Q : Fin 2 → DyadicSquare)
    (ρ : Fin 2 → Measure Plane) (mass : Fin 2 → ℝ → ℝ) (N q c J : ℕ)
    (lam sig : ℝ) (k : Fin 2 → PolicyDescriptor → ℕ)
    (h : Fin 2 → Plane → ℂ) (Ψ : ℝ → ℝ) (row : CellPath × CellPath) : ℝ≥0∞ :=
  sourceAngularH c N Ψ
    (fun z => sourceAngularTransform (ρ 0) ((Q 0).descendant row.1).carrier
      (((2:ℝ)^N)^(-mass 0 c))
      (inheritedCircleSymbol (outerDescriptorList (mass 0) N q c) id (k 0)
        (Q 0) (ρ 0) (mass 0) N lam sig J 0 (h 0)) z.1 z.2)
    (fun z => sourceAngularTransform (ρ 1) ((Q 1).descendant row.2).carrier
      (((2:ℝ)^N)^(-mass 1 c))
      (inheritedCircleSymbol (outerDescriptorList (mass 1) N q c) id (k 1)
        (Q 1) (ρ 1) (mass 1) N lam sig J 0 (h 1)) z.1 z.2)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
public noncomputable def restorationArcBound (N H : ℕ) (lam sig : ℝ) : ENNReal :=
  (((4*N+1)^(2*H+1):ℕ):ENNReal)*((N+1:ℕ):ENNReal)*(((N+1)^3+1:ℕ):ENNReal)*
    ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig)))
public noncomputable def restorationDiscardBound (N H : ℕ) (lam : ℝ) : ENNReal :=
  ENNReal.ofReal (((2:ℝ)^N)^(-2:ℝ))+
    (((4*N+1)^(2*H+1):ℕ):ENNReal)*ENNReal.ofReal (((2:ℝ)^N)^(-lam))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology
public noncomputable def sourceShellBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
public noncomputable def sourceShellLowpass (n : ℕ) (r : ℝ) : ℝ := sourceShellBump (r/(2:ℝ)^n)
public noncomputable def sourceShellBand (n : ℕ) (r : ℝ) : ℝ := sourceShellLowpass (n+1) r - sourceShellLowpass n r
theorem sourceShellLowpass_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (sourceShellLowpass n) :=
  sourceShellBump.contDiff.comp (contDiff_id.div_const _)
theorem sourceShellBand_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (sourceShellBand n) :=
  (sourceShellLowpass_smooth (n+1)).sub (sourceShellLowpass_smooth n)
theorem sourceShellLowpass_one (n : ℕ) {r : ℝ} (hr : |r| ≤ (2:ℝ)^n) :
    sourceShellLowpass n r = 1 := by
  apply sourceShellBump.one_of_mem_closedBall
  change dist (r/(2:ℝ)^n) 0 ≤ 1
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^n)]
  exact (div_le_one (by positivity)).mpr hr
theorem sourceShellLowpass_zero (n : ℕ) {r : ℝ} (hr : (2:ℝ)^(n+1) ≤ |r|) :
    sourceShellLowpass n r = 0 := by
  apply sourceShellBump.zero_of_le_dist
  change 2 ≤ dist (r/(2:ℝ)^n) 0
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^n)]
  apply (le_div_iff₀ (by positivity)).mpr
  simpa [pow_succ, mul_comm] using hr
theorem sourceShellBand_abs_le (n : ℕ) (r : ℝ) : |sourceShellBand n r| ≤ 1 := by
  have ha : 0 ≤ sourceShellLowpass (n+1) r := sourceShellBump.nonneg
  have hb : sourceShellLowpass (n+1) r ≤ 1 := sourceShellBump.le_one
  have hc : 0 ≤ sourceShellLowpass n r := sourceShellBump.nonneg
  have hd : sourceShellLowpass n r ≤ 1 := sourceShellBump.le_one
  rw [sourceShellBand, abs_le]
  constructor <;> linarith
theorem sourceShellBand_support_bounds (n : ℕ) {r : ℝ} (hr : sourceShellBand n r ≠ 0) :
    (2:ℝ)^n ≤ |r| ∧ |r| ≤ (2:ℝ)^(n+2) := by
  have hpow : (2:ℝ)^n ≤ 2^(n+1) := by rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0:ℝ)<2) n]
  constructor
  · by_contra h
    have hle : |r| ≤ (2:ℝ)^n := (not_le.mp h).le
    exact hr (by rw [sourceShellBand, sourceShellLowpass_one (n+1) (hle.trans hpow),
      sourceShellLowpass_one n hle, sub_self])
  · by_contra h
    have hle : (2:ℝ)^(n+2) ≤ |r| := (not_le.mp h).le
    have hpow' : (2:ℝ)^(n+1) ≤ 2^(n+2) := by
      exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)
    exact hr (by rw [sourceShellBand, sourceShellLowpass_zero (n+1) hle,
      sourceShellLowpass_zero n (hpow'.trans hle), sub_self])
theorem sourceShellBand_support (n : ℕ) : Function.support (sourceShellBand n) ⊆ dyadicShell (n+1) := by
  intro r hr
  have h := sourceShellBand_support_bounds n hr
  change (2:ℝ)^((↑(n+1 : ℕ):ℝ)-1) ≤ |r| ∧ |r| ≤ (2:ℝ)^((↑(n+1 : ℕ):ℝ)+1)
  rw [show (↑(n+1 : ℕ):ℝ)-1 = (n:ℝ) by push_cast; ring,
    show (↑(n+1 : ℕ):ℝ)+1 = (↑(n+2 : ℕ):ℝ) by push_cast; ring,
    Real.rpow_natCast, Real.rpow_natCast]
  exact h
theorem sourceShellBand_compact (n : ℕ) : HasCompactSupport (sourceShellBand n) :=
  HasCompactSupport.intro (dyadicShell_compact (n+1)) (fun r hr => by
    by_contra h
    exact hr (sourceShellBand_support n h))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric
open scoped ContDiff
public noncomputable def assemblyShellBump : ContDiffBump (5/4 : ℝ) where
  rIn := 3/4
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric
public noncomputable def rootPatchEnvelope (x : Plane) (r : ℝ) : DyadicSquare :=
  ⟨x 0-2*r,x 1-2*r,4*r⟩
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
public noncomputable def DyadicSquare.dilate (Q : DyadicSquare) (s : ℝ) : DyadicSquare :=
  ⟨s*Q.x,s*Q.y,s*Q.side⟩
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal Convolution
public noncomputable def sourceSmoothDensity (α : Measure Plane) (b : Plane → ℝ) (x : Plane) : ℝ :=
  ∫ y, b (x-y) ∂α
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
public noncomputable def radialEnergyPrefactor (s p : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (sourceEnergyConstant 2 s))^(p/2) *
    (ENNReal.ofReal (sourceEnergyConstant 1 (2-s)))^(p/2)
public noncomputable def radialEnergyMajorant (α β : Measure Plane) (D s t p : ℝ) : ℝ≥0∞ :=
  ((ENNReal.ofReal (D+1))^p * (ENNReal.ofReal ((D+1)^(t-(2-s)*p)))^(1/2 : ℝ)) *
    ((angularEnergyConstant (t/(2-p)))^((2-p)/2) *
      (rieszEnergy β t)^(1/2 : ℝ) * (2*rieszEnergy α s)^(p/2))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
public def PublishedPlanarRadialMoment : Prop :=
  ∀ (α β : ProbabilityMeasure Plane) (δ : ℝ), 0 < δ → δ < 1 →
    IsCompact (α : Measure Plane).support →
    IsCompact (β : Measure Plane).support →
    Disjoint (α : Measure Plane).support (β : Measure Plane).support →
    rieszEnergy α (1 + δ / 2) < ∞ →
    rieszEnergy β (1 - δ / 4) < ∞ →
    (∫⁻ x, (sourceDensityNorm (1 + δ / 8)
      ((α : Measure Plane).map (sourceRadialUnit x))) ^ (1 + δ / 8) ∂β) < ∞
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped SchwartzMap FourierTransform
theorem fourier_real_dilate (f : ℝ → ℂ) {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    𝓕 (fun r => f (r/a)) x = |a| • 𝓕 f (a*x) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have h := Measure.integral_comp_div
    (fun r : ℝ => Complex.exp (↑(-2 * Real.pi * r * (a*x)) * Complex.I) • f r) a
  rw [← h]
  apply integral_congr_ae
  filter_upwards with r
  have he : -2 * Real.pi * (r/a) * (a*x) = -2 * Real.pi * r * x := by field_simp
  rw [he]
public noncomputable def sourceInverseKernel (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (2*Real.pi)⁻¹ • 𝓕 f (x/(2*Real.pi))
theorem sourceInverseKernel_formula (f : ℝ → ℂ) (x : ℝ) :
    sourceInverseKernel f x = (2*Real.pi)⁻¹ •
      ∫ r, Complex.exp (↑(-x*r) * Complex.I) * f r := by
  rw [sourceInverseKernel, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards with r
  have he : -2 * Real.pi * r * (x/(2*Real.pi)) = -x*r := by
    field_simp
  rw [he, smul_eq_mul]
theorem sourceInverseKernel_dilate (f : ℝ → ℂ) {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    sourceInverseKernel (fun r => f (r/a)) x = |a| • sourceInverseKernel f (a*x) := by
  rw [sourceInverseKernel, fourier_real_dilate f ha]
  have he : a*(x/(2*Real.pi)) = (a*x)/(2*Real.pi) := by ring
  rw [he, smul_comm]
  rfl
public noncomputable def sourceShellSchwartz (n : ℕ) : 𝓢(ℝ, ℂ) :=
  ((sourceShellBand_compact n).toSchwartzMap (sourceShellBand_smooth n)).postcompCLM
    Complex.ofRealCLM
@[simp] theorem sourceShellSchwartz_apply (n : ℕ) (r : ℝ) :
    sourceShellSchwartz n r = (sourceShellBand n r : ℂ) := rfl
public noncomputable def sourceShellKernel (n : ℕ) : ℝ → ℂ := sourceInverseKernel (sourceShellSchwartz n)
theorem sourceShellKernel_integrable (n : ℕ) : Integrable (sourceShellKernel n) := by
  have h := ((𝓕 (sourceShellSchwartz n)).integrable.comp_div
    (by positivity : 2*Real.pi ≠ 0)).smul ((2*Real.pi)⁻¹)
  change Integrable (fun x => (2*Real.pi)⁻¹ • 𝓕 (⇑(sourceShellSchwartz n)) (x/(2*Real.pi)))
  convert h using 1
  funext x
  rw [Pi.smul_apply, SchwartzMap.fourier_coe]
theorem sourceShellBand_dilate (n : ℕ) (r : ℝ) :
    sourceShellBand n r = sourceShellBand 0 (r/(2:ℝ)^n) := by
  simp only [sourceShellBand, sourceShellLowpass, zero_add, pow_zero, pow_one, div_one]
  congr 1
  rw [pow_succ, div_div]
theorem sourceShellKernel_dilate (n : ℕ) (x : ℝ) :
    sourceShellKernel n x = (2:ℝ)^n • sourceShellKernel 0 ((2:ℝ)^n*x) := by
  have he : (sourceShellSchwartz n : ℝ → ℂ) =
      fun r => sourceShellSchwartz 0 (r/(2:ℝ)^n) := by
    funext r
    simp only [sourceShellSchwartz_apply, sourceShellBand_dilate n r]
  rw [sourceShellKernel, he, sourceInverseKernel_dilate _ (by positivity),
    abs_of_pos (by positivity : (0:ℝ)<2^n)]
  rfl
theorem sourceShellKernel_uniform_L1 (n : ℕ) :
    (∫ x, ‖sourceShellKernel n x‖) = ∫ x, ‖sourceShellKernel 0 x‖ := by
  simp_rw [sourceShellKernel_dilate n, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0:ℝ)<2^n)]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => ‖sourceShellKernel 0 x‖) ((2:ℝ)^n), smul_eq_mul,
    abs_of_pos (by positivity : (0:ℝ)<(2^n)⁻¹)]
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Filter
open scoped FourierTransform
public noncomputable def kernelMeasureConvolution (K : ℝ → ℂ) (τ : Measure ℝ) (x : ℝ) : ℂ :=
  ∫ y, K (x-y) ∂τ
theorem kernelMeasureConvolution_prod_integrable (K : ℝ → ℂ)
    (hK : Continuous K) (hi : Integrable K) (τ : Measure ℝ) [IsFiniteMeasure τ] :
    Integrable (fun z : ℝ × ℝ => K (z.1-z.2)) (volume.prod τ) := by
  apply (integrable_prod_iff' (hK.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mpr
  constructor
  · filter_upwards with y
    exact hi.comp_sub_right y
  · have he : (fun y : ℝ => ∫ x : ℝ, ‖K (x-y)‖) = fun _ => ∫ x, ‖K x‖ := by
      funext y
      exact integral_sub_right_eq_self (fun x => ‖K x‖) y
    change Integrable (fun y : ℝ => ∫ x : ℝ, ‖K (x-y)‖) τ
    rw [he]
    exact integrable_const _
theorem kernelMeasureConvolution_L1 (K : ℝ → ℂ)
    (hK : Continuous K) (hi : Integrable K) (τ : Measure ℝ) [IsFiniteMeasure τ] :
    Integrable (kernelMeasureConvolution K τ) ∧
      (∫ x, ‖kernelMeasureConvolution K τ x‖) ≤ τ.real univ * ∫ x, ‖K x‖ := by
  have hp := kernelMeasureConvolution_prod_integrable K hK hi τ
  have hc : Integrable (kernelMeasureConvolution K τ) := hp.integral_prod_left
  refine ⟨hc, ?_⟩
  calc
    _ ≤ ∫ x, ∫ y, ‖K (x-y)‖ ∂τ := integral_mono hc.norm hp.integral_norm_prod_left
      (fun x => norm_integral_le_integral_norm _)
    _ = ∫ y, ∫ x, ‖K (x-y)‖ ∂volume ∂τ := integral_integral_swap hp.norm
    _ = _ := by
      simp_rw [integral_sub_right_eq_self (fun x => ‖K x‖)]
      rw [integral_const, smul_eq_mul]
theorem sourceShellKernel_continuous (n : ℕ) : Continuous (sourceShellKernel n) := by
  have h := (𝓕 (sourceShellSchwartz n)).continuous.comp
    (continuous_id.div_const (2*Real.pi))
  change Continuous (fun x => (2*Real.pi)⁻¹ • 𝓕 (⇑(sourceShellSchwartz n)) (x/(2*Real.pi)))
  convert (continuous_const (y := (2*Real.pi)⁻¹)).smul h using 1
  funext x
  simp only [id_eq, SchwartzMap.fourier_coe]
  rfl
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped ENNReal
public noncomputable def sourceShellMultiplier (τ : Measure ℝ) (n : ℕ) (r : ℝ) : ℂ :=
  (sourceShellBand n r : ℂ) * charFun τ r
theorem sourceShellMultiplier_continuous (τ : Measure ℝ) [IsFiniteMeasure τ] (n : ℕ) :
    Continuous (sourceShellMultiplier τ n) :=
  (Complex.continuous_ofReal.comp (sourceShellBand_smooth n).continuous).mul continuous_charFun
theorem sourceShellMultiplier_zero (τ : Measure ℝ) (n : ℕ) (r : ℝ)
    (hr : r ∉ dyadicShell (n+1)) : sourceShellMultiplier τ n r = 0 := by
  have he : sourceShellBand n r = 0 := by
    by_contra hn
    exact hr (sourceShellBand_support n hn)
  simp only [sourceShellMultiplier, he, Complex.ofReal_zero, zero_mul]
theorem sourceShellMultiplier_compact (τ : Measure ℝ) (n : ℕ) :
    HasCompactSupport (sourceShellMultiplier τ n) :=
  HasCompactSupport.intro (dyadicShell_compact (n+1)) (sourceShellMultiplier_zero τ n)
theorem sourceShellMultiplier_memLp (τ : Measure ℝ) [IsFiniteMeasure τ] (n : ℕ) (p : ℝ≥0∞) :
    MemLp (sourceShellMultiplier τ n) p volume :=
  (sourceShellMultiplier_continuous τ n).memLp_of_hasCompactSupport
    (sourceShellMultiplier_compact τ n)
theorem sourceShellMultiplier_energy_le (τ : Measure ℝ) [IsFiniteMeasure τ] (n : ℕ) :
    (∫ r, ‖sourceShellMultiplier τ n r‖^2) ≤ shellEnergy τ (n+1) := by
  have he : (∫ r in dyadicShell (n+1), ‖sourceShellMultiplier τ n r‖^2) =
      ∫ r, ‖sourceShellMultiplier τ n r‖^2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => by
      rw [sourceShellMultiplier_zero τ n r hr, norm_zero, zero_pow (by norm_num)])
  rw [← he]
  apply setIntegral_mono_on
    (((sourceShellMultiplier_continuous τ n).norm.pow 2).continuousOn.integrableOn_compact
      (dyadicShell_compact (n+1))) (shell_energy_integrable τ (n+1))
    (dyadicShell_compact (n+1)).measurableSet
  intro r _
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [sourceShellMultiplier, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (sourceShellBand_abs_le n r) (norm_nonneg _)).trans_eq
    (one_mul _)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Filter
theorem sourceInverseKernel_measure (f : ℝ → ℂ) (hf : Continuous f) (hi : Integrable f)
    (τ : Measure ℝ) [IsFiniteMeasure τ] (x : ℝ) :
    kernelMeasureConvolution (sourceInverseKernel f) τ x =
      sourceInverseKernel (fun r => f r * charFun τ r) x := by
  let g : ℝ × ℝ → ℂ := fun z =>
    Complex.exp (↑(-x*z.1)*Complex.I) * f z.1 * Complex.exp (↑(z.1*z.2)*Complex.I)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hb : Integrable (fun z : ℝ × ℝ => ‖f z.1‖ * (1:ℝ)) (volume.prod τ) :=
    hi.norm.mul_prod (integrable_const 1)
  have hp : Integrable g (volume.prod τ) := hb.mono' hg.aestronglyMeasurable (by
    filter_upwards with z
    simp [g, Complex.norm_exp, Complex.mul_re])
  have he (r y : ℝ) : Complex.exp (↑(-(x-y)*r)*Complex.I) * f r = g (r,y) := by
    have ha : (↑(-(x-y)*r) : ℂ)*Complex.I =
        ↑(-x*r)*Complex.I + ↑(r*y)*Complex.I := by push_cast; ring
    rw [ha, Complex.exp_add]
    dsimp [g]
    ring
  unfold kernelMeasureConvolution
  simp_rw [sourceInverseKernel_formula, he]
  rw [integral_smul, ← integral_integral_swap hp]
  congr 1
  apply integral_congr_ae
  filter_upwards with r
  dsimp [g]
  rw [integral_const_mul, charFun_apply_real]
  simp only [Complex.ofReal_mul]
  rw [mul_assoc]
theorem shellKernelMeasureConvolution_fourier (τ : Measure ℝ) [IsFiniteMeasure τ]
    (n : ℕ) (x : ℝ) :
    kernelMeasureConvolution (sourceShellKernel n) τ x =
      sourceInverseKernel (sourceShellMultiplier τ n) x := by
  exact sourceInverseKernel_measure (sourceShellSchwartz n)
    (sourceShellSchwartz n).continuous (sourceShellSchwartz n).integrable τ x
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Filter
open scoped FourierTransform SchwartzMap
 theorem integrable_fourier_pairing (f : ℝ → ℂ) (hf : Integrable f)
    (g : 𝓢(ℝ, ℂ)) :
    (∫ x, g x * 𝓕 f x) = ∫ x, 𝓕 g x * f x := by
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (μ := volume) (ν := volume)
    (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar
    (by fun_prop : Continuous (fun p : ℝ × ℝ => innerₗ ℝ p.1 p.2)) hf g.integrable
  simpa only [ContinuousLinearMap.mul_apply', Real.fourier_eq,
    VectorFourier.fourierIntegral, LinearMap.flip_apply,
    innerₗ_apply_apply, real_inner_comm, SchwartzMap.fourier_coe, mul_comm] using h
 theorem fourier_L2_ae (f : ℝ → ℂ) (h1 : Integrable f) (h2 : MemLp f 2 volume) :
    (⇑(𝓕 (h2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 (h2.toLp f))).locallyIntegrable (by norm_num))
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ h1).locallyIntegrable
  intro g hg hc
  let φ : 𝓢(ℝ, ℂ) := (hc.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have he := congrArg (fun T : 𝓢'(ℝ, ℂ) => T φ)
    (Lp.fourier_toTemperedDistribution_eq (h2.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at he
  have hf : (∫ x, 𝓕 φ x * (h2.toLp f) x) = ∫ x, 𝓕 φ x * f x :=
    integral_congr_ae (h2.coeFn_toLp.mono (fun x hx => by dsimp only; rw [hx]))
  have hh := integrable_fourier_pairing f h1 φ
  change (∫ x, (g x : ℂ) * (𝓕 (h2.toLp f) : Lp ℂ 2 volume) x) =
    ∫ x, (g x : ℂ) * 𝓕 f x
  exact (he.symm.trans hf).trans hh.symm
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Filter
open scoped FourierTransform SchwartzMap ComplexInnerProductSpace
 theorem integral_sq_norm_toLp (f : ℝ → ℂ) (hf : MemLp f 2 volume) :
    (∫ x, ‖f x‖^2) = ‖hf.toLp f‖^2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hf.toLp f)
  rw [L2.inner_def] at h
  simp only [inner_self_eq_norm_sq_to_K] at h
  norm_cast at h
  calc
    _ = ∫ x, ‖(hf.toLp f) x‖^2 := integral_congr_ae
      (hf.coeFn_toLp.symm.mono (fun x hx => by dsimp only; rw [hx]))
    _ = _ := h
 theorem integrable_fourier_memLp_two (f : ℝ → ℂ) (h1 : Integrable f)
    (h2 : MemLp f 2 volume) : MemLp (𝓕 f) 2 volume :=
  MemLp.ae_eq (fourier_L2_ae f h1 h2) (Lp.memLp (𝓕 (h2.toLp f) : Lp ℂ 2 volume))
 theorem integrable_fourier_plancherel (f : ℝ → ℂ) (h1 : Integrable f)
    (h2 : MemLp f 2 volume) : (∫ x, ‖𝓕 f x‖^2) = ∫ x, ‖f x‖^2 := by
  have he := fourier_L2_ae f h1 h2
  calc
    _ = ∫ x, ‖(𝓕 (h2.toLp f) : Lp ℂ 2 volume) x‖^2 :=
      integral_congr_ae (he.symm.mono (fun x hx => by dsimp only; rw [hx]))
    _ = ‖𝓕 (h2.toLp f)‖^2 := by
      have h := integral_sq_norm_toLp _ (Lp.memLp (𝓕 (h2.toLp f)))
      simpa only [Lp.toLp_coeFn] using h
    _ = _ := by rw [Lp.norm_fourier_eq, integral_sq_norm_toLp f h2]
 theorem sourceInverseKernel_continuous (f : ℝ → ℂ) (hf : Integrable f) :
    Continuous (sourceInverseKernel f) := by
  exact (continuous_const (y := (2*Real.pi)⁻¹)).smul ((VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf).comp
      (continuous_id.div_const (2*Real.pi)))
 theorem sourceInverseKernel_memLp_two (f : ℝ → ℂ) (h1 : Integrable f)
    (h2 : MemLp f 2 volume) : MemLp (sourceInverseKernel f) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (sourceInverseKernel_continuous f h1).aestronglyMeasurable).mpr
  have hi := ((integrable_fourier_memLp_two f h1 h2).integrable_norm_pow
    (by norm_num : (2:ℕ) ≠ 0)).comp_div (by positivity : 2*Real.pi ≠ 0)
  simpa only [sourceInverseKernel, norm_smul, Real.norm_eq_abs, mul_pow] using
    hi.const_mul (|(2*Real.pi)⁻¹|^2)
 theorem sourceInverseKernel_plancherel (f : ℝ → ℂ) (h1 : Integrable f)
    (h2 : MemLp f 2 volume) :
    (∫ x, ‖sourceInverseKernel f x‖^2) = (2*Real.pi)⁻¹ * ∫ r, ‖f r‖^2 := by
  simp_rw [sourceInverseKernel, norm_smul, Real.norm_eq_abs, mul_pow]
  rw [integral_const_mul, Measure.integral_comp_div (fun x => ‖𝓕 f x‖^2),
    smul_eq_mul, abs_of_pos (by positivity : (0:ℝ)<2*Real.pi),
    abs_of_pos (by positivity : (0:ℝ)<(2*Real.pi)⁻¹),
    integrable_fourier_plancherel f h1 h2]
  field_simp
 theorem shellKernelMeasureConvolution_L2 (τ : Measure ℝ) [IsFiniteMeasure τ] (n : ℕ) :
    MemLp (kernelMeasureConvolution (sourceShellKernel n) τ) 2 volume ∧
    (∫ x, ‖kernelMeasureConvolution (sourceShellKernel n) τ x‖^2) ≤
      (2*Real.pi)⁻¹ * shellEnergy τ (n+1) := by
  have he : kernelMeasureConvolution (sourceShellKernel n) τ =
      sourceInverseKernel (sourceShellMultiplier τ n) := funext
    (shellKernelMeasureConvolution_fourier τ n)
  rw [he]
  have h1 : Integrable (sourceShellMultiplier τ n) :=
    memLp_one_iff_integrable.mp (sourceShellMultiplier_memLp τ n 1)
  have h2 := sourceShellMultiplier_memLp τ n 2
  refine ⟨sourceInverseKernel_memLp_two _ h1 h2, ?_⟩
  rw [sourceInverseKernel_plancherel _ h1 h2]
  exact mul_le_mul_of_nonneg_left (sourceShellMultiplier_energy_le τ n) (by positivity)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Filter
 theorem signed_difference_balance (τ σ : Measure ℝ)
    [IsFiniteMeasure τ] [IsFiniteMeasure σ] :
    τ + (τ.toSignedMeasure-σ.toSignedMeasure).toJordanDecomposition.negPart =
    σ + (τ.toSignedMeasure-σ.toSignedMeasure).toJordanDecomposition.posPart := by
  apply Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp
  rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
  have h := SignedMeasure.toSignedMeasure_toJordanDecomposition
    (τ.toSignedMeasure-σ.toSignedMeasure)
  unfold JordanDecomposition.toSignedMeasure at h
  exact (sub_eq_sub_iff_add_eq_add.mp h).symm.trans (add_comm _ _)
 theorem kernelMeasureConvolution_sub_jordan (K : ℝ → ℂ)
    (hK : Continuous K) (hi : Integrable K) (τ σ : Measure ℝ)
    [IsFiniteMeasure τ] [IsFiniteMeasure σ] :
    (fun x => kernelMeasureConvolution K τ x-kernelMeasureConvolution K σ x) =ᵐ[volume]
    (fun x => kernelMeasureConvolution K
      (τ.toSignedMeasure-σ.toSignedMeasure).toJordanDecomposition.posPart x -
      kernelMeasureConvolution K
      (τ.toSignedMeasure-σ.toSignedMeasure).toJordanDecomposition.negPart x) := by
  let P := (τ.toSignedMeasure-σ.toSignedMeasure).toJordanDecomposition.posPart
  let N := (τ.toSignedMeasure-σ.toSignedMeasure).toJordanDecomposition.negPart
  have hτ := (kernelMeasureConvolution_prod_integrable K hK hi τ).prod_right_ae
  have hσ := (kernelMeasureConvolution_prod_integrable K hK hi σ).prod_right_ae
  have hP := (kernelMeasureConvolution_prod_integrable K hK hi P).prod_right_ae
  have hN := (kernelMeasureConvolution_prod_integrable K hK hi N).prod_right_ae
  filter_upwards [hτ,hσ,hP,hN] with x hxτ hxσ hxP hxN
  have he := congrArg (fun μ : Measure ℝ => ∫ y, K (x-y) ∂μ)
    (signed_difference_balance τ σ)
  rw [integral_add_measure hxτ hxN, integral_add_measure hxσ hxP] at he
  exact sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm _ _))
 theorem kernelMeasureConvolution_sub_L1 (K : ℝ → ℂ)
    (hK : Continuous K) (hi : Integrable K) (τ σ : Measure ℝ)
    [IsFiniteMeasure τ] [IsFiniteMeasure σ] :
    Integrable (fun x => kernelMeasureConvolution K τ x-kernelMeasureConvolution K σ x) ∧
    (∫ x, ‖kernelMeasureConvolution K τ x-kernelMeasureConvolution K σ x‖) ≤
      (τ.toSignedMeasure-σ.toSignedMeasure).totalVariation.real univ * ∫ x, ‖K x‖ := by
  let P := (τ.toSignedMeasure-σ.toSignedMeasure).toJordanDecomposition.posPart
  let N := (τ.toSignedMeasure-σ.toSignedMeasure).toJordanDecomposition.negPart
  obtain ⟨hP,bP⟩ := kernelMeasureConvolution_L1 K hK hi P
  obtain ⟨hN,bN⟩ := kernelMeasureConvolution_L1 K hK hi N
  have he := kernelMeasureConvolution_sub_jordan K hK hi τ σ
  refine ⟨(hP.sub hN).congr he.symm, ?_⟩
  calc
    _ = ∫ x, ‖kernelMeasureConvolution K P x-kernelMeasureConvolution K N x‖ :=
      integral_congr_ae (he.mono (fun x hx => congrArg norm hx))
    _ ≤ ∫ x, ‖kernelMeasureConvolution K P x‖+‖kernelMeasureConvolution K N x‖ :=
      integral_mono (hP.sub hN).norm (hP.norm.add hN.norm) (fun x => norm_sub_le _ _)
    _ = (∫ x, ‖kernelMeasureConvolution K P x‖)+(∫ x, ‖kernelMeasureConvolution K N x‖) :=
      integral_add hP.norm hN.norm
    _ ≤ P.real univ * (∫ x, ‖K x‖)+N.real univ * (∫ x, ‖K x‖) := add_le_add bP bN
    _ = _ := by rw [← add_mul, SignedMeasure.totalVariation, measureReal_add_apply]
 theorem shellKernelMeasureConvolution_sub_L1 (τ σ : Measure ℝ)
    [IsFiniteMeasure τ] [IsFiniteMeasure σ] (n : ℕ) :
    Integrable (fun x => kernelMeasureConvolution (sourceShellKernel n) τ x-
      kernelMeasureConvolution (sourceShellKernel n) σ x) ∧
    (∫ x, ‖kernelMeasureConvolution (sourceShellKernel n) τ x-
      kernelMeasureConvolution (sourceShellKernel n) σ x‖) ≤
      (τ.toSignedMeasure-σ.toSignedMeasure).totalVariation.real univ *
      ∫ x, ‖sourceShellKernel 0 x‖ := by
  simpa only [sourceShellKernel_uniform_L1] using kernelMeasureConvolution_sub_L1
    (sourceShellKernel n) (sourceShellKernel_continuous n) (sourceShellKernel_integrable n) τ σ
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Filter
open scoped ENNReal Topology
public noncomputable def shellL2Term (τN : ℕ → FiniteMeasure ℝ) (n : ℕ) : Lp (α := ℝ) ℂ 2 volume :=
  (shellKernelMeasureConvolution_L2 (τN (n+1)) n).1.toLp
    (kernelMeasureConvolution (sourceShellKernel n) (τN (n+1)))
public noncomputable def shellL1Error (τ : FiniteMeasure ℝ) (τN : ℕ → FiniteMeasure ℝ)
    (n : ℕ) : Lp (α := ℝ) ℂ 1 volume :=
  (memLp_one_iff_integrable.mpr (shellKernelMeasureConvolution_sub_L1 τ (τN (n+1)) n).1).toLp
    (fun x => kernelMeasureConvolution (sourceShellKernel n) τ x-
      kernelMeasureConvolution (sourceShellKernel n) (τN (n+1)) x)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Filter
open scoped FourierTransform SchwartzMap Topology
 theorem sourceInverseSchwartz_integrable (f : 𝓢(ℝ, ℂ)) : Integrable (sourceInverseKernel f) := by
  have h := (𝓕 f).integrable.comp_div (by positivity : 2*Real.pi ≠ 0)
  change Integrable (fun x => (2*Real.pi)⁻¹ • 𝓕 (⇑f) (x/(2*Real.pi)))
  convert h.smul ((2*Real.pi)⁻¹) using 1
  funext x
  rw [Pi.smul_apply, SchwartzMap.fourier_coe]
public noncomputable def sourceLowpassSchwartz : 𝓢(ℝ, ℂ) :=
  (sourceShellBump.hasCompactSupport.toSchwartzMap sourceShellBump.contDiff).postcompCLM Complex.ofRealCLM
@[simp] theorem sourceLowpassSchwartz_apply (r : ℝ) :
    sourceLowpassSchwartz r = (sourceShellLowpass 0 r : ℂ) := by
  simp [sourceLowpassSchwartz, sourceShellLowpass]
public noncomputable def sourceLowKernel : ℝ → ℂ := sourceInverseKernel sourceLowpassSchwartz
 theorem sourceLowKernel_integrable : Integrable sourceLowKernel :=
  sourceInverseSchwartz_integrable sourceLowpassSchwartz
public noncomputable def sourceLowTerm (τ : FiniteMeasure ℝ) : Lp (α := ℝ) ℂ 1 volume :=
  (memLp_one_iff_integrable.mpr (kernelMeasureConvolution_L1 sourceLowKernel
    (sourceInverseKernel_continuous _ sourceLowpassSchwartz.integrable)
    sourceLowKernel_integrable τ).1).toLp (kernelMeasureConvolution sourceLowKernel τ)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Filter
open scoped FourierTransform SchwartzMap Topology ENNReal
public noncomputable def schwartzLpTest (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : 𝓢(ℝ, ℂ)) :
    Lp (α := ℝ) ℂ p volume →L[ℂ] ℂ :=
  (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ).comp
    (Lp.toTemperedDistributionCLM ℂ volume p)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def angularTestWidth (N : ℕ) (σ : ℝ) (J i n : ℕ) : ℝ :=
  (2-(i:ℝ)/(J:ℝ))/(2:ℝ)^n*((2:ℝ)^N)^(500*σ)
public noncomputable def angularTestRadius (N : ℕ) (σ : ℝ) (l : ℕ) : ℝ :=
  min 1 (1/(2:ℝ)^l*((2:ℝ)^N)^(50*σ))
theorem angularTestRadius_pos (N : ℕ) (σ : ℝ) (l : ℕ) :
    0 < angularTestRadius N σ l := by unfold angularTestRadius; positivity
theorem angularTestWidth_lower (N : ℕ) (σ : ℝ) {J i : ℕ}
    (hJ : 0 < J) (hi : i ≤ J) (n : ℕ) :
    ((2:ℝ)^N)^(500*σ)/(2:ℝ)^n ≤ angularTestWidth N σ J i n := by
  have hj : 0 < (J:ℝ) := Nat.cast_pos.mpr hJ
  have hi' : (i:ℝ) ≤ J := Nat.cast_le.mpr hi
  have hcoeff : 1 ≤ 2-(i:ℝ)/(J:ℝ) := by
    have := (div_le_one hj).mpr hi'
    linarith
  unfold angularTestWidth
  calc
    _ = (1/(2:ℝ)^n)*((2:ℝ)^N)^(500*σ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hcoeff (by positivity)) (by positivity)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal FourierTransform
variable {d : ℕ}
public noncomputable def gaussianDampedMeasure (β : Measure (Space d)) : Measure (Space d) :=
  β.withDensity (fun x => ENNReal.ofReal (Real.exp (-(Real.pi^2/2)*‖x‖^2)))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory Set
open scoped ENNReal
public def angularTubeEvent {d : ℕ} (v : Space d) (W : ℝ) : Set (Sphere d) :=
  {w | ‖perpendicularPart (w:Space d) v‖ ≤ W}
public noncomputable def finiteTubeCount {d : ℕ} {ι : Type*} (S : Finset ι)
    (v : ι → Space d) (W : ℝ) (w : Sphere d) : ℕ := by
  classical
  exact (S.filter (fun i => w ∈ angularTubeEvent (v i) W)).card
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
public noncomputable def radialFrequencyMap {d : ℕ} (z : ℝ × Sphere d) : Space d :=
  z.1 • (z.2 : Space d)
public def radialFrequencyAnnulus (B : ℝ) : Set ℝ := {t | B ≤ |t| ∧ |t| ≤ 2*B}
public noncomputable def radialFrequencyMeasure {d : ℕ} (ν : Measure (Sphere d)) (B : ℝ) :
    Measure (Space d) := Measure.map radialFrequencyMap
      ((volume.restrict (radialFrequencyAnnulus B)).prod ν)
public def radialWindow (a r : ℝ) : Set ℝ := Ioo (a-r) (a+r) ∪ Ioo (-a-r) (-a+r)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public instance radialFrequencyMeasure_finite (ν : Measure (Sphere d)) [IsFiniteMeasure ν] (B : ℝ) :
    IsFiniteMeasure (radialFrequencyMeasure ν B) := by
  have hsub : radialFrequencyAnnulus B ⊆ Icc (-2*|B|) (2*|B|) := by
    intro t ht
    have hab : |t| ≤ 2*|B| := ht.2.trans (by nlinarith [le_abs_self B])
    simpa only [mem_Icc,neg_mul] using abs_le.mp hab
  have : IsFiniteMeasure (volume.restrict (radialFrequencyAnnulus B)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      apply (measure_mono hsub).trans_lt
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_lt_top⟩
  unfold radialFrequencyMeasure
  infer_instance
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def gaussianAmplifiedMeasure (μ : Measure (Space d)) : Measure (Space d) :=
  μ.withDensity (fun x => ENNReal.ofReal (Real.exp ((Real.pi^2/2)*‖x‖^2)))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def halfDimensionalShellConstant (d : ℕ) : ℝ :=
  ((Real.pi/2)^((d:ℝ)/2))⁻¹ *
    (Real.exp 1*8*(2:ℝ)^((d:ℝ)/2)*gaussianBallConstant (Nat.ceil ((d:ℝ)/2+1))) *
    (16*Real.pi)^((d:ℝ)/2)*gaussianBallConstant (Nat.ceil ((d:ℝ)/2))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def radialIntervalMeasure (ν : Measure (Sphere d)) (H : ℝ) : Measure (Space d) :=
  Measure.map radialFrequencyMap ((volume.restrict (Icc (-H) H)).prod ν)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace
variable {d : ℕ}
public noncomputable def scalarProjectionLaw (μ : Measure (Space d)) (w : Space d) : Measure ℝ :=
  μ.map (fun x => inner ℝ x w)
public instance scalarProjectionLaw_finite (μ : Measure (Space d)) [IsFiniteMeasure μ] (w : Space d) :
    IsFiniteMeasure (scalarProjectionLaw μ w) := by unfold scalarProjectionLaw; infer_instance
public noncomputable def projectionCollision (μ : Measure (Space d)) (w : Space d) (ε : ℝ) : ℝ≥0∞ :=
  (μ.prod μ) {z : Space d × Space d | |inner ℝ (z.1-z.2) w| ≤ ε}
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def projectionGoodSet (μ : Measure (Space d)) (W T : ℝ) : Set (Sphere d) :=
  {w | projectionCollision μ (w:Space d) W ≤ ENNReal.ofReal T}
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
namespace Regularization
public noncomputable def conditionalProjectionGoodSet (Q : DyadicCube d) (ρ : Measure (Space d))
    (P : CellPath d) (W T : ℝ) : Set (Sphere d) :=
  if 0 < ρ (Q.descendant P).carrier then
    projectionGoodSet (ProbabilityTheory.cond ρ (Q.descendant P).carrier) W T else ∅
end Regularization
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
open Set Metric MeasureTheory
variable {d : ℕ}
public noncomputable def parallelTestCells (Q : DyadicCube d) (ρ : Measure (Space d))
    (g p : ℕ) (P : CellPath d) : Finset (CellPath d) :=
  occupiedCenterCells Q ρ p (Q.descendant P).center (10*((d:ℝ)+1)/(2:ℝ)^g)
public noncomputable def parallelTestCount (Q : DyadicCube d) (ρ : Measure (Space d))
    (g p : ℕ) (P : CellPath d) (W : ℝ) (w : Sphere d) : ℕ :=
  finiteTubeCount (parallelTestCells Q ρ g p P)
    (fun c => (Q.descendant c).center-(Q.descendant P).center) W w
public noncomputable def parallelPackingConstant (d : ℕ) : ℕ :=
  max ((2*Nat.ceil (20*((d:ℝ)+1)+2*Real.sqrt d)+1)^d)
    ((2*Nat.ceil (2+2*Real.sqrt d)+1)^d)
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory Metric
open scoped ENNReal
namespace Regularization
variable {d : ℕ}
public noncomputable def parallelGoodSet (Q : DyadicCube d) (ρ : Measure (Space d))
    (g p : ℕ) (P : CellPath d) (W T : ℝ) : Set (Sphere d) :=
  if 0 < ρ (Q.descendant P).carrier then
    {w | (parallelTestCount Q ρ g p P W w : ℝ≥0∞) ≤ ENNReal.ofReal T} else ∅
end Regularization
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
public def descriptorValid (N : ℕ) : PolicyDescriptor → Prop
  | .parallel g p => g ≤ p ∧ p ≤ N
  | .projection p t => p ≤ t ∧ t ≤ N
public noncomputable def descriptorGoodDirections (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (P : List (Fin d → Bool)) :
    PolicyDescriptor → Set (Sphere d)
  | .parallel g p => Regularization.parallelGoodSet Q ρ g p P (angularTestWidth N σ J i p)
      (((2:ℝ)^N)^(PlanarFalconer.height
        (fun n : ℕ => m n-((d:ℝ)/2)*(n:ℝ)/N) g p+1000*((d:ℝ)+1)*σ))
  | .projection p t => Regularization.conditionalProjectionGoodSet Q ρ P
      (angularTestWidth N σ J i t)
      ((1/(2:ℝ)^(t-p))*((2:ℝ)^N)^(
        Regularization.profileDrop m N ((d:ℝ)/2) p t+1000*((d:ℝ)+1)*σ))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public def PublishedGnomonicSurface : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    Measure.map (@gnomonicChart n)
      ((volume : Measure (Space n)).withDensity (fun x => ENNReal.ofReal (gnomonicDensity x))) =
        (sphereMeasure (n+1)).restrict (northHemisphere n)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory Set
public noncomputable def coordinateEquiv (n : ℕ) : Space (n+1) ≃ᵐ Space n × ℝ :=
  ((MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0)).trans
      (((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ))).trans
        (MeasurableEquiv.prodComm : ℝ × Space n ≃ᵐ Space n × ℝ))
public noncomputable def coordinateJoin {n : ℕ} (x : Space n) (u : ℝ) : Space (n+1) :=
  (coordinateEquiv n).symm (x,u)
theorem coordinateJoin_eq {n : ℕ} (x : Space n) (u : ℝ) :
    coordinateJoin x u = WithLp.toLp 2 (Fin.cons u (WithLp.ofLp x)) := by
  change WithLp.toLp 2 (Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) 0 u
    (WithLp.ofLp x)) = _
  rw [Fin.insertNth_zero]
  simp only [cast_eq]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem coordinateJoin_inner {n : ℕ} (x y : Space n) (u v : ℝ) :
    inner ℝ (coordinateJoin x u) (coordinateJoin y v) = u*v + inner ℝ x y := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_succ]
  simp [coordinateJoin_eq]
  ring
theorem coordinateJoin_norm_sq {n : ℕ} (x : Space n) (u : ℝ) :
    ‖coordinateJoin x u‖^2 = u^2+‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,coordinateJoin_inner,real_inner_self_eq_norm_sq]
  ring
public noncomputable def chartPole (n : ℕ) : Space (n+2) :=
  coordinateJoin (0 : Space (n+1)) 1
public noncomputable def chartAxis (n : ℕ) : Space (n+2) :=
  coordinateJoin (coordinateJoin (0 : Space n) 1) 0
public noncomputable def transverseLift {n : ℕ} (x : Space n) : Space (n+2) :=
  coordinateJoin (coordinateJoin x 0) 0
@[simp] theorem chartPole_norm (n : ℕ) : ‖chartPole n‖ = 1 := by
  have h := coordinateJoin_norm_sq (0 : Space (n+1)) 1
  norm_num at h
  dsimp [chartPole]
  rcases h with h | h
  · exact h
  · nlinarith [norm_nonneg (coordinateJoin (0 : Space (n+1)) 1)]
@[simp] theorem chartAxis_norm (n : ℕ) : ‖chartAxis n‖ = 1 := by
  have h₁ := coordinateJoin_norm_sq (0 : Space n) 1
  have h₂ := coordinateJoin_norm_sq (coordinateJoin (0 : Space n) 1) 0
  dsimp [chartAxis]
  norm_num at h₁ h₂
  rcases h₁ with h₁ | h₁
  · nlinarith
  · nlinarith [norm_nonneg (coordinateJoin (0 : Space n) 1)]
@[simp] theorem transverseLift_norm {n : ℕ} (x : Space n) : ‖transverseLift x‖ = ‖x‖ := by
  have h₁ := coordinateJoin_norm_sq x 0
  have h₂ := coordinateJoin_norm_sq (coordinateJoin x 0) 0
  dsimp [transverseLift]
  norm_num at h₁ h₂
  nlinarith [norm_nonneg (coordinateJoin (coordinateJoin x 0) 0),norm_nonneg x]
@[simp] theorem chartPole_inner_transverse {n : ℕ} (x : Space n) :
    inner ℝ (chartPole n) (transverseLift x) = 0 := by
  simp [chartPole,transverseLift,coordinateJoin_inner]
@[simp] theorem chartPole_inner_axis (n : ℕ) :
    inner ℝ (chartPole n) (chartAxis n) = 0 := by
  simp [chartPole,chartAxis,coordinateJoin_inner]
@[simp] theorem transverseLift_inner_axis {n : ℕ} (x : Space n) :
    inner ℝ (transverseLift x) (chartAxis n) = 0 := by
  simp [transverseLift,chartAxis,coordinateJoin_inner]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff SchwartzMap
public noncomputable def phaseOscillator (φ : ℝ → ℝ) (Λ x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (Λ : ℂ) * (φ x : ℂ))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff Topology
public noncomputable def smoothReciprocal (τ : ℝ) (hτ : 0 < τ) (u : ℝ) : ℝ :=
  (1 - PlanarFalconer.sineZeroCutoff τ hτ u) * u⁻¹
theorem smoothReciprocal_contDiff (τ : ℝ) (hτ : 0 < τ) :
    ContDiff ℝ ∞ (smoothReciprocal τ hτ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    have hb := (PlanarFalconer.sineZeroCutoff τ hτ).eventuallyEq_one
    have he : smoothReciprocal τ hτ =ᶠ[𝓝 0] (fun _ => 0) := by
      filter_upwards [hb] with y hy
      simp [smoothReciprocal,hy]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact (contDiffAt_const.sub (PlanarFalconer.sineZeroCutoff τ hτ).contDiffAt).mul
      (contDiffAt_id.inv hx)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def chartAmplitude {n : ℕ} (b : Sphere (n+2) → ℂ)
    (y : Space n) (u : ℝ) : ℂ := b (gnomonicChart (coordinateJoin y u))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def rotatedChartAmplitude {n : ℕ}
    (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (b : Sphere (n+2) → ℂ)
    (y : Space n) (u : ℝ) : ℂ := chartAmplitude (fun w => b (sphereMap e w)) y u
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff
public noncomputable def capBump {d : ℕ} (δ : ℝ) (hδ : 0 < δ) (c : Sphere d) :
    ContDiffBump (c : Space d) where
  rIn := δ/2
  rOut := δ
  rIn_pos := half_pos hδ
  rIn_lt_rOut := half_lt_self hδ
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
public noncomputable def unitCapBump (d : ℕ) : ContDiffBump (0 : Space d) where
  rIn := 1
  rOut := 2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := one_lt_two
section InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end InnerProduct
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric
private theorem sphere_separated_card {d : ℕ} (S : Finset (Sphere d)) {δ : ℝ}
    (hδ : 0 < δ) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ/2 < dist x y) :
    (S.card : ℝ) ≤ (4/δ+1)^d := by
  have hinj : Function.Injective (fun x : Sphere d => (x : Space d)) := Subtype.val_injective
  have hh := separated_ball_card (S.image (fun x : Sphere d => (x : Space d))) (0 : Space d)
    (half_pos hδ) (show (0 : ℝ) ≤ 1 by norm_num) (by
      intro x hx y hy hxy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      exact (hsep a ha b hb (fun hab => hxy (congrArg Subtype.val hab))).le) (by
      intro x hx
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
      simpa only [dist_zero_right,sphere_norm] using (le_refl (1 : ℝ)))
  rw [Finset.card_image_of_injective S hinj] at hh
  have hr : 2*1/(δ/2)+1 = 4/δ+1 := by ring
  simpa only [hr] using hh
theorem finite_separated_cap_net (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset (Sphere d),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ/2 < dist x y) ∧
      (∀ w : Sphere d, ∃ c ∈ S, dist w c ≤ δ/2) ∧
      (S.card : ℝ) ≤ (4/δ+1)^d ∧
      (∀ w : Sphere d, ((S.filter (fun c => dist w c ≤ δ)).card : ℝ) ≤ (5 : ℝ)^d) := by
  classical
  let P : Finset (Sphere d) → Prop := fun S =>
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ/2 < dist x y
  let K : Set ℕ := {k | ∃ S : Finset (Sphere d), P S ∧ S.card = k}
  have hK : BddAbove K := by
    obtain ⟨N,hN⟩ := exists_nat_ge ((4/δ+1)^d)
    refine ⟨N,?_⟩
    intro k hk
    obtain ⟨S,hS,rfl⟩ := hk
    exact_mod_cast (sphere_separated_card S hδ hS).trans hN
  have hne : K.Nonempty := ⟨0,∅,(by simp [P]),rfl⟩
  obtain ⟨k,hk,hmax⟩ := hK.exists_isGreatest_of_nonempty hne
  obtain ⟨S,hS,hcard⟩ := hk
  refine ⟨S,hS,?_,sphere_separated_card S hδ hS,?_⟩
  · intro w
    by_contra hn
    have hfar : ∀ c ∈ S, δ/2 < dist w c := by
      simpa only [not_exists,not_and,not_le] using hn
    have hw : w ∉ S := by
      intro hw
      have hh := hfar w hw
      simp only [dist_self] at hh
      linarith
    have hS' : P (insert w S) := by
      intro x hx y hy hxy
      by_cases hxw : x = w
      · subst x
        have hyw : y ≠ w := fun h => hxy h.symm
        have hyS : y ∈ S := Finset.mem_of_mem_insert_of_ne hy hyw
        exact hfar y hyS
      · have hxS : x ∈ S := Finset.mem_of_mem_insert_of_ne hx hxw
        by_cases hyw : y = w
        · subst y
          simpa only [dist_comm] using hfar x hxS
        · exact hS x hxS y (Finset.mem_of_mem_insert_of_ne hy hyw) hxy
    have hbad := hmax (show (insert w S).card ∈ K from ⟨insert w S,hS',rfl⟩)
    rw [Finset.card_insert_of_notMem hw,← hcard] at hbad
    omega
  · intro w
    exact separated_sphere_overlap S hδ (fun x hx y hy hxy => (hS x hx y hy hxy).le) w
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
public noncomputable def rotatedChartCurve {n : ℕ}
    (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (y : Space n) (u : ℝ) : Space (n+2) :=
  e (gnomonicChart (coordinateJoin y u))
@[simp] theorem rotatedChartCurve_norm {n : ℕ}
    (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (y : Space n) (u : ℝ) :
    ‖rotatedChartCurve e y u‖ = 1 := by
  simp only [rotatedChartCurve,LinearIsometryEquiv.norm_map,sphere_norm]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
public noncomputable def capDenominator {d : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (S : Finset (Sphere d)) (x : Space d) : ℝ :=
  ∑ c ∈ S, capBump δ hδ c x
theorem capDenominator_contDiff {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (Sphere d)) : ContDiff ℝ ∞ (capDenominator δ hδ S) :=
  ContDiff.sum (fun c _ => (capBump δ hδ c).contDiff)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff Topology
public noncomputable def capReciprocal {d : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (S : Finset (Sphere d)) (x : Space d) : ℝ :=
  smoothReciprocal 1 zero_lt_one (capDenominator δ hδ S x)
theorem capReciprocal_contDiff {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (Sphere d)) : ContDiff ℝ ∞ (capReciprocal δ hδ S) :=
  (smoothReciprocal_contDiff 1 zero_lt_one).comp (capDenominator_contDiff hδ S)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
public noncomputable def normalizedCap {d : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (S : Finset (Sphere d)) (c : Sphere d) (x : Space d) : ℝ :=
  capBump δ hδ c x * capReciprocal δ hδ S x
theorem normalizedCap_contDiff {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (Sphere d)) (c : Sphere d) : ContDiff ℝ ∞ (normalizedCap δ hδ S c) :=
  (capBump δ hδ c).contDiff.mul (capReciprocal_contDiff hδ S)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
public noncomputable def cutoffCapCenters {d : ℕ} (δ : ℝ) (S : Finset (Sphere d))
    (U : Set (Sphere d)) : Finset (Sphere d) :=
  S.filter (fun c => ∀ z : Sphere d, dist z c ≤ δ → z ∈ U)
public noncomputable def capCutoffAmbient {d : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (S : Finset (Sphere d)) (U : Set (Sphere d)) (x : Space d) : ℝ :=
  ∑ c ∈ cutoffCapCenters δ S U, normalizedCap δ hδ S c x
theorem capCutoffAmbient_contDiff {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (Sphere d)) (U : Set (Sphere d)) :
    ContDiff ℝ ∞ (capCutoffAmbient δ hδ S U) :=
  ContDiff.sum (fun c _ => normalizedCap_contDiff hδ S c)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
theorem descriptor_count_subpower (C : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type*} (I : Finset ι),
      I.card ≤ (N+1)^C → (I.card : ℝ) ≤ ((2 : ℝ)^N)^σ := by
  obtain ⟨N₀,hN₀⟩ := PlanarFalconer.fixed_polynomial_subpower C hσ
  refine ⟨N₀,?_⟩
  intro N hN ι I hI
  have hh : (I.card : ℝ) ≤ ((N : ℝ)+1)^C := by exact_mod_cast hI
  apply hh.trans
  exact (pow_le_pow_left₀ (by positivity : 0 ≤ (N : ℝ)+1)
    (by linarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N] : (N : ℝ)+1 ≤ 4*(N : ℝ)+1) C).trans (hN₀ N hN)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def anchoredMask {d : ℕ} (Q : DyadicCube d) (n : ℕ)
    (F : List (Fin d → Bool) → Sphere d → ℝ) (x : Space d) (w : Sphere d) : ℝ :=
  ∑ p ∈ cubePaths d n, if x ∈ (Q.descendant p).carrier then F p w else 0
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def anchoredBufferedMask {d : ℕ} (Q : DyadicCube d) (g : ℕ)
    (δ : ℝ) (hδ : 0 < δ) (S : Finset (Sphere d))
    (U : List (Fin d → Bool) → Set (Sphere d)) : Space d → Sphere d → ℝ :=
  anchoredMask Q g (fun p w => capCutoffAmbient δ hδ S (U p) w)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff Topology
open PlanarFalconer (PolicyDescriptor descriptorAnchor descriptorLength)
variable {d : ℕ}
public noncomputable def descriptorMaskRadius (N : ℕ) (σ : ℝ) (b : PolicyDescriptor) : ℝ :=
  angularTestRadius N σ (descriptorLength b)/8
theorem descriptorMaskRadius_pos (N : ℕ) (σ : ℝ) (b : PolicyDescriptor) :
    0 < descriptorMaskRadius N σ b := by
  exact div_pos (angularTestRadius_pos N σ _) (by norm_num)
public noncomputable def descriptorMask (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor)
    (S : Finset (Sphere d)) : Space d → Sphere d → ℝ :=
  anchoredBufferedMask Q (descriptorAnchor b) (descriptorMaskRadius N σ b)
    (descriptorMaskRadius_pos N σ b) S
    (fun p => descriptorGoodDirections Q ρ m N σ J (i+1) p b)
public def descriptorEndpointGood (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor) :
    Set (Space d × Sphere d) :=
  {z | ∀ p ∈ cubePaths d (descriptorAnchor b), z.1 ∈ (Q.descendant p).carrier →
    z.2 ∈ descriptorGoodDirections Q ρ m N σ J i p b}
public noncomputable def descriptorPairTests (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (B : Finset PolicyDescriptor) : Set (Space d × Space d) :=
  {z | ∀ b ∈ B,
    (z.1,normalizeToSphere w₀ (z.1-z.2)) ∈ descriptorEndpointGood Q ρ m N σ J i b ∧
    (z.2,normalizeToSphere w₀ (z.1-z.2)) ∈ descriptorEndpointGood Q ρ m N σ J i b}
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Polynomial
open scoped BigOperators
public noncomputable def sphereStationaryConstant (n : ℕ) : ℂ :=
  ((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) *
    Complex.exp (-(Real.pi : ℂ) * n / 4 * Complex.I)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped BigOperators ContDiff
public noncomputable def quadraticJetCoefficient {n : ℕ} (j : ℕ) (a : Space n → ℂ) : ℂ :=
  sphereStationaryConstant n / ((2 * Complex.I)^j * (j.factorial : ℂ)) *
    ((Laplacian.laplacian : (Space n → ℂ) → (Space n → ℂ))^[j] a) 0
@[simp] theorem quadraticJetCoefficient_zero {n : ℕ} (a : Space n → ℂ) :
    quadraticJetCoefficient 0 a = sphereStationaryConstant n * a 0 := by
  simp [quadraticJetCoefficient]
public def PublishedQuadraticStationary : Prop :=
  ∀ (n J : ℕ), 2 ≤ n → 1 ≤ J → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (a : Space n → ℂ), ContDiff ℝ ∞ a →
      tsupport a ⊆ Metric.closedBall (0 : Space n) 1 →
      ∀ B : ℝ, 0 ≤ B →
        (∀ k ≤ 2*J+n+1, ∀ x, ‖iteratedFDeriv ℝ k a x‖ ≤ B) →
        ∀ Λ : ℝ, 1 ≤ Λ →
          ‖((Λ ^ ((n : ℝ)/2) : ℝ) : ℂ) *
              (∫ x : Space n, Complex.exp (-(Complex.I*(Λ : ℂ)/2)*
                (‖x‖^2 : ℝ)) * a x) -
            ∑ j ∈ Finset.range J,
              ((Λ ^ (-(j : ℝ)) : ℝ) : ℂ) * quadraticJetCoefficient j a‖ ≤
            C * Λ ^ (-(J : ℝ)) * B
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped BigOperators ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℂ) := inferInstance
noncomputable local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℂ) := inferInstance
public noncomputable def directionalLaplacianTrace {n : ℕ} (v : Fin n → E) :
    (E →L[ℝ] E →L[ℝ] ℂ) →L[ℝ] ℂ :=
  ∑ i : Fin n, (ContinuousLinearMap.apply ℝ ℂ (v i)).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℂ) (v i))
@[simp] theorem directionalLaplacianTrace_apply {n : ℕ} (v : Fin n → E)
    (T : E →L[ℝ] E →L[ℝ] ℂ) : directionalLaplacianTrace v T = ∑ i : Fin n, T (v i) (v i) := by
  simp [directionalLaplacianTrace]
public noncomputable def directionalLaplacian {n : ℕ} (v : Fin n → E) (f : E → ℂ) : E → ℂ :=
  fun x => directionalLaplacianTrace v (fderiv ℝ (fderiv ℝ f) x)
section Parameters
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
public noncomputable def verticalDirections (n : ℕ) : Fin n → P × Space n :=
  fun i => (0, (EuclideanSpace.basisFun (Fin n) ℝ) i)
end Parameters
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
public noncomputable def mixedUnitCapBump (d : ℕ) : ContDiffBump (0 : Space d) where
  rIn := 1
  rOut := 2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := one_lt_two
private theorem capBump_eq_mixedUnit {d : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (c : Sphere d) (x : Space d) :
    capBump δ hδ c x = mixedUnitCapBump d ((δ/2)⁻¹ • (x-(c : Space d))) := by
  have hr : δ/(δ/2) = 2 := by field_simp
  simp only [ContDiffBump.apply, capBump, mixedUnitCapBump, hr,
    div_one, inv_one, one_smul, sub_zero]
theorem iteratedFDeriv_affine_scale_bound {d : ℕ} {f : Space d → ℝ}
    (hf : ContDiff ℝ ∞ f) (c : Space d) (s : ℝ) (k : ℕ) (x : Space d) :
    ‖iteratedFDeriv ℝ k (fun y => f (s • (y-c))) x‖ ≤
      ‖iteratedFDeriv ℝ k f (s • (x-c))‖ * |s|^k := by
  let L : Space d →L[ℝ] Space d := s • ContinuousLinearMap.id ℝ (Space d)
  have he : (fun y => f (s • (y-c))) = fun y => (f ∘ L) (-c+y) := by
    funext y
    simp [L, sub_eq_add_neg, add_comm]
  rw [he, iteratedFDeriv_comp_add_left]
  rw [L.iteratedFDeriv_comp_right hf _ (by first | simp | exact WithTop.coe_le_coe.mpr le_top | exact le_top)]
  have hL : ‖L‖ ≤ |s| := by
    calc
      ‖L‖ = |s| * ‖ContinuousLinearMap.id ℝ (Space d)‖ := by
        simp only [L, norm_smul, Real.norm_eq_abs]
      _ ≤ |s| * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg s)
      _ = |s| := mul_one _
  have h := (iteratedFDeriv ℝ k f (L (-c+x))).norm_compContinuousLinearMap_le
    (fun _ : Fin k => L)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  apply h.trans
  have hp : ‖L‖^k ≤ |s|^k := pow_le_pow_left₀ (norm_nonneg L) hL k
  simpa only [L, smul_apply, ContinuousLinearMap.id_apply,
    sub_eq_add_neg, add_comm] using mul_le_mul_of_nonneg_left hp
      (norm_nonneg (iteratedFDeriv ℝ k f (L (-c+x))))
theorem capBump_ambient_derivatives (d k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ) (hδ : 0 < δ) (c : Sphere d) (x : Space d),
      ‖iteratedFDeriv ℝ k (capBump δ hδ c) x‖ ≤ C*(δ⁻¹)^k := by
  obtain ⟨B,hB,hBb⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (mixedUnitCapBump d) x‖ ≤ B := by
    have hper (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ j (mixedUnitCapBump d) x‖ ≤ B := by
      obtain ⟨B, hB⟩ := (((mixedUnitCapBump d).hasCompactSupport.iteratedFDeriv j).norm).exists_bound_of_continuous
        ((((mixedUnitCapBump d).contDiff (n := (⊤ : ℕ∞))).continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top : (j : ℕ∞ω) ≤ ∞)).norm)
      exact ⟨max B 0, le_max_right _ _, fun x => (by simpa using hB x : ‖iteratedFDeriv ℝ j (mixedUnitCapBump d) x‖ ≤ B).trans (le_max_left _ _)⟩
    choose Bf hBf0 hBf using hper
    exact ⟨∑ j ∈ Finset.range (k+1), Bf j, Finset.sum_nonneg fun j _ => hBf0 j, fun j hj x =>
      (hBf j x).trans (Finset.single_le_sum (fun l _ => hBf0 l) (Finset.mem_range.mpr (by omega)))⟩
  refine ⟨B*2^k, mul_nonneg hB (by positivity), ?_⟩
  intro δ hδ c x
  have he : (capBump δ hδ c : Space d → ℝ) =
      fun y => mixedUnitCapBump d ((δ/2)⁻¹ • (y-(c : Space d))) := by
    funext y
    exact capBump_eq_mixedUnit δ hδ c y
  rw [he]
  have hh := iteratedFDeriv_affine_scale_bound (mixedUnitCapBump d).contDiff
    (c : Space d) ((δ/2)⁻¹) k x
  have hs : |(δ/2)⁻¹| = 2*δ⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (half_pos hδ))]
    field_simp
  apply hh.trans
  rw [hs, mul_pow]
  calc
    _ ≤ B * (2^k*(δ⁻¹)^k) := mul_le_mul_of_nonneg_right (hBb k le_rfl _) (by positivity)
    _ = _ := by ring
theorem capBump_ambient_derivative_zero {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (c : Sphere d) (x : Space d) (hfar : δ < ‖x-(c : Space d)‖) (k : ℕ) :
    iteratedFDeriv ℝ k (capBump δ hδ c) x = 0 := by
  have hn : x ∉ tsupport (capBump δ hδ c) := by
    rw [(capBump δ hδ c).tsupport_eq]
    exact not_le.mpr hfar
  have he := (notMem_tsupport_iff_eventuallyEq.mp hn).iteratedFDeriv ℝ k
  simpa using he.self_of_nhds
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff BigOperators
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
theorem compact_iteratedFDeriv_bound {f : E → F} (hf : ContDiff ℝ ∞ f)
    {K : Set E} (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  choose A hA using fun i : ℕ => hK.exists_bound_of_continuousOn
    ((hf.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top : (i : ℕ∞ω) ≤ ∞)).continuousOn)
  let C := ∑ i ∈ Finset.range (n+1), max 0 (A i)
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro i hi x hx
  apply (hA i x hx).trans
  apply (le_max_right 0 (A i)).trans
  exact Finset.single_le_sum (fun j _ => le_max_left 0 (A j)) (by
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
public noncomputable def mixedCompositionBudget (B : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ c : OrderedFinpartition n, ∏ j, B (c.partSize j)
theorem mixedCompositionBudget_nonneg {B : ℕ → ℝ} (hB : ∀ i, 0 ≤ B i) (n : ℕ) :
    0 ≤ mixedCompositionBudget B n := by
  exact Finset.sum_nonneg (fun c _ => Finset.prod_nonneg (fun j _ => hB _))
theorem mixed_composition_derivative_bound {f : E → F} {g : F → G} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x))
    {B : ℕ → ℝ} {C D : ℝ} (hC : 0 ≤ C)
    (n : ℕ)
    (houter : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hinner : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ B i*D^i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ mixedCompositionBudget B n*C*D^n := by
  rw [iteratedFDeriv_comp hg hf (WithTop.coe_le_coe.mpr le_top)]
  simp only [FormalMultilinearSeries.taylorComp, mixedCompositionBudget,
    Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro c _
  apply (c.norm_compAlongOrderedFinpartition_le _ _).trans
  change ‖iteratedFDeriv ℝ c.length g (f x)‖ *
    (∏ j, ‖iteratedFDeriv ℝ (c.partSize j) f x‖) ≤ _
  have hp : (∏ j, ‖iteratedFDeriv ℝ (c.partSize j) f x‖) ≤
      ∏ j, B (c.partSize j)*D^(c.partSize j) := by
    apply Finset.prod_le_prod
    · intro j _; exact norm_nonneg _
    · intro j _; exact hinner _ (c.partSize_pos j) (c.partSize_le j)
  have he : (∏ j, D^(c.partSize j)) = D^n := by
    simpa using c.prod_sigma_eq_prod (fun _ => D)
  calc
    _ ≤ C * (∏ j, B (c.partSize j)*D^(c.partSize j)) :=
      mul_le_mul (houter _ c.length_le) hp
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) hC
    _ = _ := by rw [Finset.prod_mul_distrib, he]; ring
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff Topology
theorem normalizedCap_ambient_derivative_zero {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (Sphere d)) (c : Sphere d) (x : Space d)
    (hfar : δ < ‖x-(c : Space d)‖) (k : ℕ) :
    iteratedFDeriv ℝ k (normalizedCap δ hδ S c) x = 0 := by
  have hn : x ∉ tsupport (capBump δ hδ c) := by
    rw [(capBump δ hδ c).tsupport_eq]
    exact not_le.mpr hfar
  have he : normalizedCap δ hδ S c =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
    change capBump δ hδ c y = (0 : ℝ) at hy
    simp only [normalizedCap,hy,zero_mul]
  simpa using (he.iteratedFDeriv ℝ k).self_of_nhds
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
theorem separated_ambient_overlap {d : ℕ} (S : Finset (Sphere d))
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ/2 ≤ dist x y) (w : Space d) :
    ((S.filter (fun c : Sphere d => dist w (c : Space d) ≤ δ)).card : ℝ) ≤ (5 : ℝ)^d := by
  classical
  let T := S.filter (fun c : Sphere d => dist w (c : Space d) ≤ δ)
  have hinj : Function.Injective (fun c : Sphere d => (c : Space d)) := Subtype.val_injective
  have he := separated_ball_card (T.image (fun c : Sphere d => (c : Space d))) w
    (half_pos hδ) hδ.le (by
      intro x hx y hy hxy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      exact hsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
        (fun hab => hxy (congrArg Subtype.val hab))) (by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      simpa only [dist_comm] using (Finset.mem_filter.mp ha).2)
  rw [Finset.card_image_of_injective T hinj] at he
  have hratio : 2*δ/(δ/2)+1 = (5 : ℝ) := by
    field_simp
    norm_num
  simpa only [hratio] using he
theorem capDenominator_global_derivatives (d k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (δ : ℝ) (hδ : 0 < δ)
      (S : Finset (Sphere d)),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ/2 ≤ dist x y) →
      ∀ w : Space d,
      ‖iteratedFDeriv ℝ k (capDenominator δ hδ S) w‖ ≤ B*(δ⁻¹)^k := by
  classical
  obtain ⟨C,hC,hCb⟩ := capBump_ambient_derivatives d k
  refine ⟨5^d*C, by positivity, ?_⟩
  intro δ hδ S hsep w
  let T := S.filter (fun c : Sphere d => dist w (c : Space d) ≤ δ)
  let f := fun c : Sphere d => iteratedFDeriv ℝ k (capBump δ hδ c) w
  have hzero (c : Sphere d) (hc : c ∈ S) (hct : c ∉ T) : f c = 0 := by
    have hd : δ < dist w (c : Space d) :=
      lt_of_not_ge (fun h => hct (Finset.mem_filter.mpr ⟨hc,h⟩))
    exact capBump_ambient_derivative_zero hδ c w (by
      simpa only [dist_eq_norm] using hd) k
  have hsum : (∑ c ∈ S, f c) = ∑ c ∈ T, f c := by
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) hzero
  change ‖iteratedFDeriv ℝ k (fun x => ∑ c ∈ S, capBump δ hδ c x) w‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply (n := k)
    (fun c _ => ((capBump δ hδ c).contDiff (n := (k : ℕ∞))).contDiffAt)]
  change ‖∑ c ∈ S, f c‖ ≤ _
  rw [hsum]
  calc
    _ ≤ ∑ c ∈ T, ‖f c‖ := norm_sum_le _ _
    _ ≤ ∑ _c ∈ T, C*(δ⁻¹)^k := Finset.sum_le_sum (fun c _ => hCb δ hδ c w)
    _ = (T.card : ℝ)*(C*(δ⁻¹)^k) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 5^d*(C*(δ⁻¹)^k) := mul_le_mul_of_nonneg_right
      (separated_ambient_overlap S hδ hsep w) (by positivity)
    _ = _ := by ring
theorem capReciprocal_global_derivatives (d k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ) (hδ : 0 < δ)
      (S : Finset (Sphere d)),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ/2 ≤ dist x y) →
      ∀ w : Space d,
      ‖iteratedFDeriv ℝ k (capReciprocal δ hδ S) w‖ ≤ C*(δ⁻¹)^k := by
  choose B hB hBb using fun j => capDenominator_global_derivatives d j
  obtain ⟨C,hC,hCb⟩ := compact_iteratedFDeriv_bound
    (smoothReciprocal_contDiff 1 zero_lt_one)
    (isCompact_closedBall (0 : ℝ) (B 0)) k
  refine ⟨mixedCompositionBudget B k*C,
    mul_nonneg (mixedCompositionBudget_nonneg hB k) hC, ?_⟩
  intro δ hδ S hsep w
  have hmem : capDenominator δ hδ S w ∈ Metric.closedBall (0 : ℝ) (B 0) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa using hBb 0 δ hδ S hsep w
  exact mixed_composition_derivative_bound
    (capDenominator_contDiff hδ S).contDiffAt
    (smoothReciprocal_contDiff 1 zero_lt_one).contDiffAt hC k
    (fun j hj => hCb j hj _ hmem)
    (fun j _ _ => hBb j δ hδ S hsep w)
theorem normalizedCap_global_derivatives (d k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ) (hδ : 0 < δ)
      (S : Finset (Sphere d)),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ/2 ≤ dist x y) →
      ∀ (c : Sphere d) (w : Space d),
      ‖iteratedFDeriv ℝ k (normalizedCap δ hδ S c) w‖ ≤ C*(δ⁻¹)^k := by
  choose B hB hBb using fun j => capBump_ambient_derivatives d j
  choose Q hQ hQb using fun j => capReciprocal_global_derivatives d j
  let A := ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ)*B j*Q (k-j)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB j)) (hQ _))
  refine ⟨A,hA,?_⟩
  intro δ hδ S hsep c w
  apply (norm_iteratedFDeriv_mul_le (capBump δ hδ c).contDiff
    (capReciprocal_contDiff hδ S) w (WithTop.coe_le_coe.mpr le_top : (k : ℕ∞ω) ≤ ∞)).trans
  change _ ≤ (∑ j ∈ Finset.range (k+1), (k.choose j : ℝ)*B j*Q (k-j))*(δ⁻¹)^k
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  calc
    _ ≤ (k.choose j : ℝ)*(B j*(δ⁻¹)^j)*(Q (k-j)*(δ⁻¹)^(k-j)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hBb j δ hδ c w) (Nat.cast_nonneg _))
        (hQb (k-j) δ hδ S hsep w) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hB j) (by positivity)))
    _ = _ := by
      have hp : (δ⁻¹)^j*(δ⁻¹)^(k-j) = (δ⁻¹)^k := by
        rw [← pow_add,Nat.add_sub_of_le hjk]
      calc
        _ = ((k.choose j : ℝ)*B j*Q (k-j))*((δ⁻¹)^j*(δ⁻¹)^(k-j)) := by ring
        _ = _ := by rw [hp]
theorem capCutoffAmbient_global_derivatives (d k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (δ : ℝ) (hδ : 0 < δ)
      (S : Finset (Sphere d)),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ/2 ≤ dist x y) →
      ∀ (U : Set (Sphere d)) (w : Space d),
      ‖iteratedFDeriv ℝ k (capCutoffAmbient δ hδ S U) w‖ ≤ B*(δ⁻¹)^k := by
  classical
  obtain ⟨C,hC,hCb⟩ := normalizedCap_global_derivatives d k
  refine ⟨5^d*C, by positivity, ?_⟩
  intro δ hδ S hsep U w
  let S₀ := cutoffCapCenters δ S U
  let T := S₀.filter (fun c : Sphere d => dist w (c : Space d) ≤ δ)
  let f := fun c : Sphere d =>
    iteratedFDeriv ℝ k (normalizedCap δ hδ S c) w
  have hsub : S₀ ⊆ S := Finset.filter_subset _ _
  have hzero (c : Sphere d) (hc : c ∈ S₀) (hct : c ∉ T) : f c = 0 := by
    have hd : δ < dist w (c : Space d) :=
      lt_of_not_ge (fun h => hct (Finset.mem_filter.mpr ⟨hc,h⟩))
    exact normalizedCap_ambient_derivative_zero hδ S c w (by
      simpa only [dist_eq_norm] using hd) k
  have hsum : (∑ c ∈ S₀, f c) = ∑ c ∈ T, f c := by
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) hzero
  change ‖iteratedFDeriv ℝ k (fun x => ∑ c ∈ S₀, normalizedCap δ hδ S c x) w‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply
    (fun c _ => ((normalizedCap_contDiff hδ S c).of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top | exact le_top)).contDiffAt)]
  change ‖∑ c ∈ S₀, f c‖ ≤ _
  rw [hsum]
  calc
    _ ≤ ∑ c ∈ T, ‖f c‖ := norm_sum_le _ _
    _ ≤ ∑ _c ∈ T, C*(δ⁻¹)^k := Finset.sum_le_sum (fun c _ => hCb δ hδ S hsep c w)
    _ = (T.card : ℝ)*(C*(δ⁻¹)^k) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 5^d*(C*(δ⁻¹)^k) := mul_le_mul_of_nonneg_right
      (separated_ambient_overlap S₀ hδ
        (fun x hx y hy hxy => hsep x (hsub hx) y (hsub hy) hxy) w) (by positivity)
    _ = _ := by ring
theorem smoothReciprocal_nonneg {τ u : ℝ} (hτ : 0 < τ) (hu : 0 ≤ u) :
    0 ≤ smoothReciprocal τ hτ u :=
  mul_nonneg (sub_nonneg.mpr (PlanarFalconer.sineZeroCutoff τ hτ).le_one)
    (inv_nonneg.mpr hu)
theorem mul_smoothReciprocal_le_one {τ u : ℝ} (hτ : 0 < τ) :
    u*smoothReciprocal τ hτ u ≤ 1 := by
  by_cases hu : u = 0
  · simp [hu]
  · calc
      u*smoothReciprocal τ hτ u = 1-PlanarFalconer.sineZeroCutoff τ hτ u := by
        unfold smoothReciprocal
        rw [mul_comm (1-_),← mul_assoc,mul_inv_cancel₀ hu,one_mul]
      _ ≤ 1 := sub_le_self _ (PlanarFalconer.sineZeroCutoff τ hτ).nonneg
theorem normalizedCap_global_nonneg {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (Sphere d)) (c : Sphere d) (x : Space d) :
    0 ≤ normalizedCap δ hδ S c x := by
  have hden : 0 ≤ capDenominator δ hδ S x :=
    Finset.sum_nonneg (fun c _ => (capBump δ hδ c).nonneg)
  exact mul_nonneg (capBump δ hδ c).nonneg (smoothReciprocal_nonneg zero_lt_one hden)
theorem normalizedCap_global_sum_le_one {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (Sphere d)) (x : Space d) :
    ∑ c ∈ S, normalizedCap δ hδ S c x ≤ 1 := by
  simp only [normalizedCap,← Finset.sum_mul]
  exact mul_smoothReciprocal_le_one zero_lt_one
theorem capCutoffAmbient_global_bounds {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (Sphere d)) (U : Set (Sphere d)) (x : Space d) :
    0 ≤ capCutoffAmbient δ hδ S U x ∧ capCutoffAmbient δ hδ S U x ≤ 1 := by
  classical
  constructor
  · exact Finset.sum_nonneg (fun c _ => normalizedCap_global_nonneg hδ S c x)
  · apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun c _ _ => normalizedCap_global_nonneg hδ S c x))
    exact normalizedCap_global_sum_le_one hδ S x
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
open scoped ContDiff
variable {d : ℕ}
public noncomputable def descriptorAmbientMask (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor)
    (S : Finset (Sphere d)) (x z : Space d) : ℝ :=
  ∑ p ∈ cubePaths d (descriptorAnchor b),
    if x ∈ (Q.descendant p).carrier then
      capCutoffAmbient (descriptorMaskRadius N σ b) (descriptorMaskRadius_pos N σ b) S
        (descriptorGoodDirections Q ρ m N σ J (i+1) p b) z
    else 0
theorem descriptorAmbientMask_on_cell (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor)
    (S : Finset (Sphere d)) (p : List (Fin d → Bool)) (hp : p.length = descriptorAnchor b)
    {x : Space d} (hx : x ∈ (Q.descendant p).carrier) (z : Space d) :
    descriptorAmbientMask Q ρ m N σ J i b S x z =
      capCutoffAmbient (descriptorMaskRadius N σ b) (descriptorMaskRadius_pos N σ b) S
        (descriptorGoodDirections Q ρ m N σ J (i+1) p b) z := by
  unfold descriptorAmbientMask
  rw [Finset.sum_eq_single p]
  · simp only [if_pos hx]
  · intro q hq hqp
    have hdis := Q.descendants_disjoint (((mem_cubePaths d _ q).mp hq).trans hp.symm) hqp
    exact if_neg (fun hq => Set.disjoint_left.mp hdis hq hx)
  · exact fun hn => (hn ((mem_cubePaths d _ p).mpr hp)).elim
theorem descriptorAmbientMask_off_parent (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor)
    (S : Finset (Sphere d)) {x : Space d} (hx : x ∉ Q.carrier) :
    descriptorAmbientMask Q ρ m N σ J i b S x = fun _ => 0 := by
  funext z
  apply Finset.sum_eq_zero
  intro p _
  exact if_neg (fun hp => hx (Q.descendant_subset p hp))
theorem descriptorAmbientMask_contDiff (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor)
    (S : Finset (Sphere d)) (x : Space d) :
    ContDiff ℝ ∞ (descriptorAmbientMask Q ρ m N σ J i b S x) := by
  apply ContDiff.sum
  intro p _
  by_cases hx : x ∈ (Q.descendant p).carrier
  · simp only [if_pos hx]
    exact capCutoffAmbient_contDiff (descriptorMaskRadius_pos N σ b) S _
  · simp only [if_neg hx]
    exact contDiff_const
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
public noncomputable def endpointTransform {d : ℕ} (ρ : Measure (Space d))
    (M : ℝ) (b : Space d → Sphere d → ℂ) (r : ℝ) (w : Sphere d) : ℂ :=
  M⁻¹ • ∫ x, Complex.exp (Complex.I * (r : ℂ) * (inner ℝ (w : Space d) x : ℂ)) * b x w ∂ρ
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
variable {d : ℕ}
public noncomputable def descriptorProduct (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (B : Finset PolicyDescriptor)
    (S : PolicyDescriptor → Finset (Sphere d)) (x : Space d) (w : Sphere d) : ℝ :=
  ∏ b ∈ B, descriptorMask Q ρ m N σ J i b (S b) x w
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff Topology
variable {d : ℕ}
public noncomputable def descriptorAmbientProduct (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)) (x z : Space d) : ℝ :=
  ∏ b ∈ B, descriptorAmbientMask Q ρ m N σ J i b (S b) x z
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer
theorem descriptorAmbientMask_global_derivatives (d k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : DyadicCube d) (ρ : Measure (Space d))
      (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor)
      (S : Finset (Sphere d)),
      (∀ w ∈ S, ∀ z ∈ S, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ (x w : Space d),
        ‖iteratedFDeriv ℝ k (descriptorAmbientMask Q ρ m N σ J i b S x) w‖ ≤
          C*((descriptorMaskRadius N σ b)⁻¹)^k := by
  obtain ⟨C,hC,hCb⟩ := capCutoffAmbient_global_derivatives d k
  refine ⟨C,hC,?_⟩
  intro Q ρ m N σ J i b S hsep x w
  by_cases hx : x ∈ Q.carrier
  · obtain ⟨p,hp,hxp⟩ := Q.mem_descendant_at_depth (descriptorAnchor b) hx
    have he := funext (descriptorAmbientMask_on_cell Q ρ m N σ J i b S p
      ((mem_cubePaths d _ p).mp hp) hxp)
    rw [he]
    exact hCb _ (descriptorMaskRadius_pos N σ b) S hsep _ w
  · rw [descriptorAmbientMask_off_parent Q ρ m N σ J i b S hx]
    simp only [iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
    exact mul_nonneg hC (pow_nonneg (inv_nonneg.mpr (descriptorMaskRadius_pos N σ b).le) k)
theorem descriptorAmbientMask_global_bounds {d : ℕ} (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (b : PolicyDescriptor) (S : Finset (Sphere d)) (x z : Space d) :
    0 ≤ descriptorAmbientMask Q ρ m N σ J i b S x z ∧
      descriptorAmbientMask Q ρ m N σ J i b S x z ≤ 1 := by
  by_cases hx : x ∈ Q.carrier
  · obtain ⟨p,hp,hxp⟩ := Q.mem_descendant_at_depth (descriptorAnchor b) hx
    rw [descriptorAmbientMask_on_cell Q ρ m N σ J i b S p
      ((mem_cubePaths d _ p).mp hp) hxp]
    exact capCutoffAmbient_global_bounds (descriptorMaskRadius_pos N σ b) S _ z
  · rw [descriptorAmbientMask_off_parent Q ρ m N σ J i b S hx]
    exact ⟨le_rfl,zero_le_one⟩
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
open scoped ContDiff
public noncomputable def normalizedDescriptorJet {d : ℕ} (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (b : PolicyDescriptor) (S : Finset (Sphere d)) (k : ℕ) (v : Fin k → Space d)
    (x : Space d) (w : Sphere d) : ℂ :=
  ((descriptorMaskRadius N σ b)^k *
    (iteratedFDeriv ℝ k (descriptorAmbientMask Q ρ m N σ J i b S x) w) v : ℝ)
theorem normalizedDescriptorJet_zero {d : ℕ} (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (b : PolicyDescriptor) (S : Finset (Sphere d)) (v : Fin 0 → Space d)
    (x : Space d) (w : Sphere d) :
    normalizedDescriptorJet Q ρ m N σ J i b S 0 v x w =
      (descriptorMask Q ρ m N σ J i b S x w : ℂ) := by
  simp only [normalizedDescriptorJet,pow_zero,iteratedFDeriv_zero_apply,one_mul]
  rfl
theorem normalizedDescriptorJet_bound (d k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : DyadicCube d) (ρ : Measure (Space d))
      (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor)
      (S : Finset (Sphere d)),
      (∀ w ∈ S, ∀ z ∈ S, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ (v : Fin k → Space d), (∀ j, ‖v j‖ ≤ 1) →
      ∀ (x : Space d) (w : Sphere d), ‖normalizedDescriptorJet Q ρ m N σ J i b S k v x w‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := descriptorAmbientMask_global_derivatives d k
  refine ⟨C,hC,?_⟩
  intro Q ρ m N σ J i b S hsep v hv x w
  have hr : 0 < descriptorMaskRadius N σ b := descriptorMaskRadius_pos N σ b
  have hprod : (∏ j, ‖v j‖) ≤ 1 :=
    Finset.prod_le_one (fun j _ => norm_nonneg (v j)) (fun j _ => hv j)
  have heval := (iteratedFDeriv ℝ k (descriptorAmbientMask Q ρ m N σ J i b S x) w).le_opNorm v
  have he : |(iteratedFDeriv ℝ k (descriptorAmbientMask Q ρ m N σ J i b S x) w) v| ≤
      C*((descriptorMaskRadius N σ b)⁻¹)^k := by
    have hh := heval.trans (mul_le_of_le_one_right (norm_nonneg _) hprod)
    exact hh.trans (hbound Q ρ m N σ J i b S hsep x w)
  rw [normalizedDescriptorJet,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (pow_nonneg hr.le k)]
  calc
    _ ≤ (descriptorMaskRadius N σ b)^k*(C*((descriptorMaskRadius N σ b)⁻¹)^k) :=
      mul_le_mul_of_nonneg_left he (pow_nonneg hr.le k)
    _ = C := by
      calc
        _ = C*((descriptorMaskRadius N σ b)*((descriptorMaskRadius N σ b)⁻¹))^k := by
          rw [mul_pow]
          ring
        _ = C := by rw [mul_inv_cancel₀ hr.ne',one_pow,mul_one]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def jetEvaluation {d k : ℕ} (v : Fin k → Space d) :
    (ContinuousMultilinearMap ℝ (fun _ : Fin k => Space d) ℝ) →L[ℝ] ℝ where
  toFun L := L v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eval_const v
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def normalizedAmbientDescriptorJet {d : ℕ} (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (b : PlanarFalconer.PolicyDescriptor) (S : Finset (Sphere d))
    (k : ℕ) (v : Fin k → Space d) (x z : Space d) : ℝ :=
  (descriptorMaskRadius N σ b)^k *
    (iteratedFDeriv ℝ k (descriptorAmbientMask Q ρ m N σ J i b S x) z) v
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
public noncomputable def descriptorJetProduct {d : ℕ} {ι : Type*} (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (F : Finset ι) (b : ι → PolicyDescriptor)
    (S : PolicyDescriptor → Finset (Sphere d)) (k : ι → ℕ)
    (v : (j : ι) → Sphere d → Fin (k j) → Space d)
    (x : Space d) (w : Sphere d) : ℂ :=
  ∏ j ∈ F, normalizedDescriptorJet Q ρ m N σ J i (b j) (S (b j)) (k j) (v j w) x w
theorem normalizedDescriptorJet_order_bound (d K : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (Q : DyadicCube d) (ρ : Measure (Space d))
      (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor)
      (S : Finset (Sphere d)),
      (∀ w ∈ S, ∀ z ∈ S, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ k ≤ K, ∀ (v : Fin k → Space d), (∀ j, ‖v j‖ ≤ 1) →
      ∀ (x : Space d) (w : Sphere d),
        ‖normalizedDescriptorJet Q ρ m N σ J i b S k v x w‖ ≤ A^k := by
  classical
  choose C hC hbound using fun k => normalizedDescriptorJet_bound d k
  let A := 1+∑ k ∈ Finset.range (K+1), C k
  have hA : 1 ≤ A := by
    have hsum := Finset.sum_nonneg (fun j _ => hC j) (s := Finset.range (K+1))
    dsimp [A]
    linarith
  refine ⟨A,hA,?_⟩
  intro Q ρ m N σ J i b S hsep k hk v hv x w
  cases k with
  | zero =>
    rw [normalizedDescriptorJet_zero,pow_zero,Complex.norm_real,Real.norm_eq_abs]
    have h := descriptorAmbientMask_global_bounds Q ρ m N σ J i b S x w
    exact (abs_of_nonneg h.1).le.trans h.2
  | succ k =>
    have hCA : C (k+1) ≤ A := by
      have hsum := Finset.single_le_sum (fun j _ => hC j)
        (Finset.mem_range.mpr (by omega : k+1 < K+1))
      dsimp [A]
      linarith
    exact (hbound (k+1) Q ρ m N σ J i b S hsep v hv x w).trans
      (hCA.trans (le_self_pow₀ hA (by omega : k+1 ≠ 0)))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
public noncomputable def sphereOscillator {d : ℕ} (Λ : ℝ) (v : Space d) (w : Sphere d) : ℂ :=
  Complex.exp (Complex.I*(Λ : ℂ)*(inner ℝ (w : Space d) v : ℂ))
@[simp] theorem sphereOscillator_norm {d : ℕ} (Λ : ℝ) (v : Space d) (w : Sphere d) :
    ‖sphereOscillator Λ v w‖ = 1 := by
  simp [sphereOscillator,Complex.norm_exp]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
public noncomputable def expandedCapTerm {d : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (v : ℝ) (Ψ : ℝ → ℝ) (v₁ v₂ : X → Space d)
    (b₁ b₂ : X → Sphere d → ℂ) : ℂ :=
  ∫ r, ∫ z : Sphere d × Sphere d, ∫ x,
    Complex.exp (Complex.I*(r : ℂ)*
      ((inner ℝ (z.1 : Space d) (v₁ x) : ℂ)+
       (inner ℝ (z.2 : Space d) (v₂ x) : ℂ))) * b₁ x z.1 * b₂ x z.2
    ∂μ ∂(sphereMeasure d).prod (sphereMeasure d)
    ∂PlanarFalconer.sourceAngularShellMeasure v Ψ
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped ComplexConjugate
public noncomputable def capPairAmplitude {d : ℕ} (η : Sphere d → ℝ)
    (b b' : Space d → Sphere d → ℂ) (x : Space d × Space d) (w : Sphere d) : ℂ :=
  (η w : ℂ) * (b x.1 w * star (b' x.2 w))
public noncomputable def endpointCapCrossTerm {d : ℕ}
    (μ μ' ν ν' : Measure (Space d)) (M M' P P' v : ℝ) (Ψ : ℝ → ℝ)
    (b b' c c' : Space d → Sphere d → ℂ) (η θ : Sphere d → ℝ) : ℂ :=
  ∫ r, ∫ z : Sphere d × Sphere d,
    ((η z.1 : ℂ)*(θ z.2 : ℂ)) *
      ((endpointTransform μ M b r z.1 * endpointTransform ν P c r z.2) *
       star (endpointTransform μ' M' b' r z.1 * endpointTransform ν' P' c' r z.2))
    ∂(sphereMeasure d).prod (sphereMeasure d)
    ∂PlanarFalconer.sourceAngularShellMeasure v Ψ
end Falconer
end OAI
end

open MeasureTheory Set Filter Real
open scoped ENNReal BigOperators ContDiff FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate
open OAI.Falconer OAI.PlanarFalconer OAI.Falconer.Regularization
public class FalcCut3 : Prop where
  t0 : ∀ {d n : ℕ} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (p q : List (Fin d → Bool)), p.length = n → q.length = n → ∀ {x x' : OAI.Falconer.Space d}, x ∈ (Q.descendant p).carrier → x' ∈ (Q.descendant q).carrier → ∀ {δ : ℝ}, (0 : ℝ) ≤ δ → ‖x - x' - ((Q.descendant p).center - (Q.descendant q).center)‖ + (8 : ℝ) * δ * ‖(Q.descendant p).center - (Q.descendant q).center‖ ≤ (2 : ℝ) * √(↑d : ℝ) * (Q.side / (2 : ℝ) ^ n) + (8 : ℝ) * δ * (√(↑d : ℝ) * Q.side)
  t1 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (p q : List (Fin d → Bool)) {x x' : OAI.Falconer.Space d}, x ∈ (Q.descendant p).carrier → x' ∈ (Q.descendant q).carrier → ‖x - x'‖ ≤ √(↑d : ℝ) * Q.side
  t2 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] (n : ℕ) (Ma Mp : ℝ), Mp ≠ (0 : ℝ) → ∀ (b : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable (Function.uncurry b) → ∀ {C : ℝ}, (∀ (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖b x w‖ ≤ C) → ∀ (r : ℝ) (w : (↑(OAI.Falconer.Sphere d) : Type)), OAI.Falconer.endpointTransform (μ.restrict Q.carrier) Ma b r w = (Mp / Ma) • ∑ p ∈ Q.occupiedPaths μ n, OAI.Falconer.endpointTransform (μ.restrict (Q.descendant p).carrier) Mp b r w
  t3 :     ∀ {d : ℕ},
      (0 : ℕ) < d →
        ∀ (Q : OAI.Falconer.DyadicCube d),
          (0 : ℝ) < Q.side →
            ∀ (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsProbabilityMeasure μ],
              (μ : Set (OAI.Falconer.Space d) → ENNReal) Q.carrierᶜ = (0 : ENNReal) →
                ∀ {s C lam : ℝ},
                  (0 : ℝ) ≤ s →
                    s ≤ (↑d : ℝ) →
                      (0 : ℝ) ≤ C →
                        (0 : ℝ) < lam →
                          (∀ (x : OAI.Falconer.Space d), ∀ r > (0 : ℝ), (μ : Set (OAI.Falconer.Space d) → ENNReal) (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ s)) →
                            ∃ (H : ℕ) (N₀ : ℕ),
                              (0 : ℕ) < H ∧
                                (↑H : ℝ) ≤ (1 : ℝ) / lam + (2 : ℝ) ∧
                                  ∀ N ≥ N₀,
                                    have B := N / H;
                                    have t := ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-lam));
                                    have L := OAI.Falconer.Regularization.regularizationLeaves Q μ N;
                                    have F := OAI.Falconer.Regularization.regularizationLabel Q μ N B;
                                    (0 : ℕ) < N ∧ (0 : ℕ) < B ∧ (↑B : ℝ) ≤ lam * (↑N : ℝ) ∧ (2 : ℝ) ^ (N / B + (2 : ℕ)) ≤ ((2 : ℝ) ^ N) ^ lam ∧ (OAI.Falconer.Regularization.regularizationIndex Q μ N B t).card ≤ N ^ ((4 : ℕ) * H + (2 : ℕ)) ∧ (μ : Set (OAI.Falconer.Space d) → ENNReal) (⋃ T ∈ OAI.Falconer.Regularization.regularizationIndex Q μ N B t, OAI.Falconer.Regularization.regularizationSet Q μ N B T)ᶜ ≤ ((2 : ENNReal) ^ ((2 : ℕ) * N))⁻¹ + (↑(N ^ ((4 : ℕ) * H + (2 : ℕ))) : ENNReal) * t ∧ ∀ T ∈ OAI.Falconer.Regularization.regularizationIndex Q μ N B t, t ≤ (OAI.Falconer.Regularization.classMeasure Q μ L F T : Set (OAI.Falconer.Space d) → ENNReal) Set.univ ∧ ∃ p ∈ L, F p = T ∧ OAI.Falconer.Regularization.RegularizedProfileData Q (OAI.Falconer.Regularization.sourceClass Q μ N B p) N s lam (OAI.Falconer.Regularization.sourceUnitProfile Q μ N B p)
  t4 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), Q.side = (1 : ℝ) → ∀ (P : OAI.Falconer.Regularization.CellPath d) {z : OAI.Falconer.Space d}, z ∈ (Q.descendant P).carrier → ‖OAI.Falconer.Regularization.cellScaleMap (List.length P) (Q.descendant P).center z‖ ≤ √(↑d : ℝ)
  t5 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) (N B : ℕ) (p : OAI.Falconer.Regularization.CellPath d), (OAI.Falconer.Regularization.sourceClass Q μ N B p).AbsolutelyContinuous μ
  t6 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) (N B : ℕ) (p : OAI.Falconer.Regularization.CellPath d), (OAI.Falconer.Regularization.sourceClass Q μ N B p : Set (OAI.Falconer.Space d) → ENNReal) Q.carrierᶜ = (0 : ENNReal)
  t7 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) (N B : ℕ) (t : ENNReal) (s lam : ℝ), (∀ T ∈ OAI.Falconer.Regularization.regularizationIndex Q μ N B t, ∃ p ∈ OAI.Falconer.Regularization.regularizationLeaves Q μ N, OAI.Falconer.Regularization.regularizationLabel Q μ N B p = T ∧ OAI.Falconer.Regularization.RegularizedProfileData Q (OAI.Falconer.Regularization.sourceClass Q μ N B p) N s lam (OAI.Falconer.Regularization.sourceUnitProfile Q μ N B p)) → ∃ (p : List ℕ → OAI.Falconer.Regularization.CellPath d), (∀ T ∈ OAI.Falconer.Regularization.regularizationIndex Q μ N B t, p T ∈ OAI.Falconer.Regularization.regularizationLeaves Q μ N) ∧ (∀ T ∈ OAI.Falconer.Regularization.regularizationIndex Q μ N B t, OAI.Falconer.Regularization.regularizationLabel Q μ N B (p T) = T) ∧ ∀ T ∈ OAI.Falconer.Regularization.regularizationIndex Q μ N B t, OAI.Falconer.Regularization.RegularizedProfileData Q (OAI.Falconer.Regularization.sourceClass Q μ N B (p T)) N s lam (OAI.Falconer.Regularization.sourceUnitProfile Q μ N B (p T))
  t8 : ∀ {d : ℕ} {σ : ℝ}, (0 : ℝ) < σ → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (Q : OAI.Falconer.DyadicCube d), Q.side = (1 : ℝ) → ∀ (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsProbabilityMeasure μ] (B : ℕ), (0 : ℕ) < B → (↑B : ℝ) ≤ σ * (↑N : ℝ) → (2 : ℝ) ^ (N / B + (2 : ℕ)) ≤ ((2 : ℝ) ^ N) ^ σ → ∀ p₀ ∈ OAI.Falconer.Regularization.regularizationLeaves Q μ N, ∀ (b : OAI.PlanarFalconer.PolicyDescriptor), OAI.Falconer.descriptorValid N b → ∀ (P : OAI.Falconer.Regularization.CellPath d), List.length P = OAI.PlanarFalconer.descriptorAnchor b → (0 : ENNReal) < (OAI.Falconer.Regularization.sourceClass Q μ N B p₀ : Set (OAI.Falconer.Space d) → ENNReal) (Q.descendant P).carrier → ∀ (ν : MeasureTheory.Measure (↑(OAI.Falconer.Sphere d) : Type)), (ν : Set (↑(OAI.Falconer.Sphere d) : Type) → ENNReal) Set.univ ≤ (1 : ENNReal) → (∀ (x : OAI.Falconer.Space d) (r : ℝ), ((2 : ℝ) ^ N) ^ (-1 : ℝ) ≤ r → r ≤ (1 : ℝ) → (ν : Set (↑(OAI.Falconer.Sphere d) : Type) → ENNReal) {w : (↑(OAI.Falconer.Sphere d) : Type) | Dist.dist (↑w : OAI.Falconer.Space d) x < r} ≤ ENNReal.ofReal (((2 : ℝ) ^ N) ^ σ * r ^ ((↑d : ℝ) / (2 : ℝ)))) → ∀ (J : ℕ), (ν : Set (↑(OAI.Falconer.Sphere d) : Type) → ENNReal) (OAI.Falconer.descriptorGoodDirections Q (OAI.Falconer.Regularization.sourceClass Q μ N B p₀) (fun (u : ℝ) => OAI.Falconer.Regularization.sourceUnitProfile Q μ N B p₀ (u / (↑N : ℝ))) N σ J (0 : ℕ) P b)ᶜ ≤ ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-σ))
  t9 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)), ∀ᵐ (x : OAI.Falconer.Space d) ∂ρ, ∀ (P : List (Fin d → Bool)), x ∈ (Q.descendant P).carrier → (0 : ENNReal) < (ρ : Set (OAI.Falconer.Space d) → ENNReal) (Q.descendant P).carrier
  t10 : ∀ {E : Type 0} {A : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : NormedCommRing A] [inst_3 : NormedAlgebra ℝ A] [NormOneClass A] [DecidableEq ι] (S : Finset ι) (f : ι → E → A) {D : ℝ}, (0 : ℝ) ≤ D → ∀ (K : ℕ) (x : E), (∀ i ∈ S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i)) → (∀ i ∈ S, ∀ k ≤ K, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ D ^ k) → ∀ k ≤ K, ‖iteratedFDeriv ℝ k (fun (z : E) => ∏ i ∈ S, f i z) x‖ ≤ ((↑S.card : ℝ) * D) ^ k
  t11 : ∀ {n : ℕ} (e : OAI.Falconer.Space (n + (2 : ℕ)) ≃ₗᵢ[ℝ] OAI.Falconer.Space (n + (2 : ℕ))) (F : OAI.Falconer.Space (n + (2 : ℕ)) → ℂ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F → ∀ (y : OAI.Falconer.Space n), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.rotatedChartAmplitude e (fun (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) => F (↑w : OAI.Falconer.Space (n + (2 : ℕ)))) y)
  t12 : ∀ (n K : ℕ), ∃ (H : ℝ), (0 : ℝ) ≤ H ∧ ∀ (B : OAI.Falconer.Space (n + (2 : ℕ)) → ℂ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B → ∀ (C D : ℝ), (0 : ℝ) ≤ C → (1 : ℝ) ≤ D → (∀ j ≤ K, ∀ (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), ‖iteratedFDeriv ℝ j B (↑w : OAI.Falconer.Space (n + (2 : ℕ)))‖ ≤ C * D ^ j) → ∀ (e : OAI.Falconer.Space (n + (2 : ℕ)) ≃ₗᵢ[ℝ] OAI.Falconer.Space (n + (2 : ℕ))) (y : OAI.Falconer.Space n), ‖y‖ ≤ (1 : ℝ) → ∀ u ∈ Set.Icc (-1 : ℝ) (1 : ℝ), ∀ k ≤ K, ‖iteratedDeriv k (OAI.Falconer.rotatedChartAmplitude e (fun (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) => B (↑w : OAI.Falconer.Space (n + (2 : ℕ)))) y) u‖ ≤ H * C * D ^ k
  t13 : ∀ {d : ℕ} (Λ : ℝ) (v₁ v₂ : OAI.Falconer.Space d) (b₁ b₂ : (↑(OAI.Falconer.Sphere d) : Type) → ℂ), ∫ (z : (↑(OAI.Falconer.Sphere d) : Type) × (↑(OAI.Falconer.Sphere d) : Type)), Complex.exp (Complex.I * (↑Λ : ℂ) * ((↑(Inner.inner ℝ (↑z.1 : OAI.Falconer.Space d) v₁) : ℂ) + (↑(Inner.inner ℝ (↑z.2 : OAI.Falconer.Space d) v₂) : ℂ))) * b₁ z.1 * b₂ z.2 ∂(OAI.Falconer.sphereMeasure d).prod (OAI.Falconer.sphereMeasure d) = (∫ (w : (↑(OAI.Falconer.Sphere d) : Type)), OAI.Falconer.sphereOscillator Λ v₁ w * b₁ w ∂OAI.Falconer.sphereMeasure d) * ∫ (w : (↑(OAI.Falconer.Sphere d) : Type)), OAI.Falconer.sphereOscillator Λ v₂ w * b₂ w ∂OAI.Falconer.sphereMeasure d
  t14 : ∀ {d : ℕ} {X : Type 0} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ] (Λ : ℝ) (v₁ v₂ : X → OAI.Falconer.Space d) (b₁ b₂ : X → (↑(OAI.Falconer.Sphere d) : Type) → ℂ) {A B : ℝ}, (0 : ℝ) ≤ A → (∀ (x : X), ‖∫ (w : (↑(OAI.Falconer.Sphere d) : Type)), OAI.Falconer.sphereOscillator Λ (v₁ x) w * b₁ x w ∂OAI.Falconer.sphereMeasure d‖ ≤ A) → (∀ (x : X) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖b₂ x w‖ ≤ B) → ‖∫ (x : X), ∫ (z : (↑(OAI.Falconer.Sphere d) : Type) × (↑(OAI.Falconer.Sphere d) : Type)), Complex.exp (Complex.I * (↑Λ : ℂ) * ((↑(Inner.inner ℝ (↑z.1 : OAI.Falconer.Space d) (v₁ x)) : ℂ) + (↑(Inner.inner ℝ (↑z.2 : OAI.Falconer.Space d) (v₂ x)) : ℂ))) * b₁ x z.1 * b₂ x z.2 ∂(OAI.Falconer.sphereMeasure d).prod (OAI.Falconer.sphereMeasure d) ∂μ‖ ≤ A * (B * (OAI.Falconer.sphereMeasure d).real Set.univ) * μ.real Set.univ
  t15 : ∀ {d : ℕ} {X : Type 0} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ] (Λ : ℝ) (v₁ v₂ : X → OAI.Falconer.Space d), Measurable v₁ → Measurable v₂ → ∀ (b₁ b₂ : X → (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable (Function.uncurry b₁) → Measurable (Function.uncurry b₂) → ∀ {B C : ℝ}, (0 : ℝ) ≤ B → (0 : ℝ) ≤ C → (∀ (x : X) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖b₁ x w‖ ≤ B) → (∀ (x : X) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖b₂ x w‖ ≤ C) → ∫ (z : (↑(OAI.Falconer.Sphere d) : Type) × (↑(OAI.Falconer.Sphere d) : Type)), ∫ (x : X), Complex.exp (Complex.I * (↑Λ : ℂ) * ((↑(Inner.inner ℝ (↑z.1 : OAI.Falconer.Space d) (v₁ x)) : ℂ) + (↑(Inner.inner ℝ (↑z.2 : OAI.Falconer.Space d) (v₂ x)) : ℂ))) * b₁ x z.1 * b₂ x z.2 ∂μ ∂(OAI.Falconer.sphereMeasure d).prod (OAI.Falconer.sphereMeasure d) = ∫ (x : X), (∫ (w : (↑(OAI.Falconer.Sphere d) : Type)), OAI.Falconer.sphereOscillator Λ (v₁ x) w * b₁ x w ∂OAI.Falconer.sphereMeasure d) * ∫ (w : (↑(OAI.Falconer.Sphere d) : Type)), OAI.Falconer.sphereOscillator Λ (v₂ x) w * b₂ x w ∂OAI.Falconer.sphereMeasure d ∂μ
  t16 : ∀ {d : ℕ} (η : (↑(OAI.Falconer.Sphere d) : Type) → ℝ) (b b' : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ) (w₀ : OAI.Falconer.Space d) (δ : ℝ), (∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), η w ≠ (0 : ℝ) → ‖(↑w : OAI.Falconer.Space d) - w₀‖ ≤ δ) → ∀ (x : OAI.Falconer.Space d × OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), OAI.Falconer.capPairAmplitude η b b' x w ≠ (0 : ℂ) → ‖(↑w : OAI.Falconer.Space d) - w₀‖ ≤ δ
  t17 : ∀ {n : ℕ} (e : OAI.Falconer.Space (n + (2 : ℕ)) ≃ₗᵢ[ℝ] OAI.Falconer.Space (n + (2 : ℕ))) (η : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type) → ℝ) (b b' : OAI.Falconer.Space (n + (2 : ℕ)) → (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type) → ℂ) (x : OAI.Falconer.Space (n + (2 : ℕ)) × OAI.Falconer.Space (n + (2 : ℕ))) (y : OAI.Falconer.Space n) (m : ℕ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.rotatedChartAmplitude e (fun (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) => (↑(η w) : ℂ)) y) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.rotatedChartAmplitude e (b x.1) y) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.rotatedChartAmplitude e (b' x.2) y) → ∀ {H B B' D : ℝ}, (0 : ℝ) ≤ H → (0 : ℝ) ≤ B → (0 : ℝ) ≤ B' → (0 : ℝ) ≤ D → ∀ (u : ℝ), (∀ k ≤ m, ‖iteratedDeriv k (OAI.Falconer.rotatedChartAmplitude e (fun (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) => (↑(η w) : ℂ)) y) u‖ ≤ H * D ^ k) → (∀ k ≤ m, ‖iteratedDeriv k (OAI.Falconer.rotatedChartAmplitude e (b x.1) y) u‖ ≤ B * D ^ k) → (∀ k ≤ m, ‖iteratedDeriv k (OAI.Falconer.rotatedChartAmplitude e (b' x.2) y) u‖ ≤ B' * D ^ k) → ∀ k ≤ m, ‖iteratedDeriv k (OAI.Falconer.rotatedChartAmplitude e (OAI.Falconer.capPairAmplitude η b b' x) y) u‖ ≤ (4 : ℝ) ^ m * H * B * B' * D ^ k
  t18 : ∀ {n : ℕ} (e : OAI.Falconer.Space (n + (2 : ℕ)) ≃ₗᵢ[ℝ] OAI.Falconer.Space (n + (2 : ℕ))) (η : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type) → ℝ) (b b' : OAI.Falconer.Space (n + (2 : ℕ)) → (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type) → ℂ) (x : OAI.Falconer.Space (n + (2 : ℕ)) × OAI.Falconer.Space (n + (2 : ℕ))) (y : OAI.Falconer.Space n), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.rotatedChartAmplitude e (fun (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) => (↑(η w) : ℂ)) y) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.rotatedChartAmplitude e (b x.1) y) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.rotatedChartAmplitude e (b' x.2) y) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.rotatedChartAmplitude e (OAI.Falconer.capPairAmplitude η b b' x) y)
  t19 : ∀ {d : ℕ} (η : (↑(OAI.Falconer.Sphere d) : Type) → ℝ), Measurable η → ∀ (b b' : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable (Function.uncurry b) → Measurable (Function.uncurry b') → Measurable (Function.uncurry (OAI.Falconer.capPairAmplitude η b b'))
  t20 : ∀ {d : ℕ} (η : (↑(OAI.Falconer.Sphere d) : Type) → ℝ) (b b' : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ) {H B B' : ℝ}, (0 : ℝ) ≤ H → (0 : ℝ) ≤ B → (∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), |η w| ≤ H) → (∀ (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖b x w‖ ≤ B) → (∀ (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖b' x w‖ ≤ B') → ∀ (x : OAI.Falconer.Space d × OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖OAI.Falconer.capPairAmplitude η b b' x w‖ ≤ H * (B * B')
  t21 : ∀ (n : ℕ), ‖OAI.Falconer.chartAxis n‖ = (1 : ℝ)
  t22 : ∀ (n : ℕ), Inner.inner ℝ (OAI.Falconer.chartPole n) (OAI.Falconer.chartAxis n) = (0 : ℝ)
  t23 : ∀ {n : ℕ} (x : OAI.Falconer.Space n), Inner.inner ℝ (OAI.Falconer.chartPole n) (OAI.Falconer.transverseLift x) = (0 : ℝ)
  t24 : ∀ (n : ℕ), ‖OAI.Falconer.chartPole n‖ = (1 : ℝ)
  t25 : ∀ (n : ℕ), MeasureTheory.MeasurePreserving (⇑(OAI.Falconer.coordinateEquiv n) : OAI.Falconer.Space (n + (1 : ℕ)) → OAI.Falconer.Space n × ℝ) MeasureTheory.MeasureSpace.volume (MeasureTheory.MeasureSpace.volume.prod MeasureTheory.MeasureSpace.volume)
  t26 : ∀ {n : ℕ} (x y : OAI.Falconer.Space n) (u v : ℝ), Inner.inner ℝ (OAI.Falconer.coordinateJoin x u) (OAI.Falconer.coordinateJoin y v) = u * v + Inner.inner ℝ x y
  t27 : ∀ {n : ℕ} (x : OAI.Falconer.Space n) (u : ℝ), ‖OAI.Falconer.coordinateJoin x u‖ ^ (2 : ℕ) = u ^ (2 : ℕ) + ‖x‖ ^ (2 : ℕ)
  t28 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : OAI.PlanarFalconer.PolicyDescriptor) (S : Finset (↑(OAI.Falconer.Sphere d) : Type)) (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), (↑w : OAI.Falconer.Space d) ∈ tsupport (OAI.Falconer.descriptorAmbientMask Q ρ m N σ J i b S x) → (x, w) ∈ OAI.Falconer.descriptorEndpointGood Q ρ m N σ J (i + (1 : ℕ)) b
  t29 : ∀ (d K : ℕ), ∃ (C : ℝ), (1 : ℝ) ≤ C ∧ ∀ (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)) (D : ℝ), (0 : ℝ) ≤ D → (∀ b ∈ B, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → (∀ b ∈ B, (OAI.Falconer.descriptorMaskRadius N σ b)⁻¹ ≤ D) → ∀ (x z : OAI.Falconer.Space d), ∀ k ≤ K, ‖iteratedFDeriv ℝ k (fun (w : OAI.Falconer.Space d) => (↑(OAI.Falconer.descriptorAmbientProduct Q ρ m N σ J i B S x w) : ℂ)) z‖ ≤ ((↑B.card : ℝ) * C * D) ^ k
  t30 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)) (x : OAI.Falconer.Space d), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.descriptorAmbientProduct Q ρ m N σ J i B S x)
  t31 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), Measurable (Function.uncurry (OAI.Falconer.descriptorAmbientProduct Q ρ m N σ J i B S))
  t32 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)) (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), OAI.Falconer.descriptorAmbientProduct Q ρ m N σ J i B S x (↑w : OAI.Falconer.Space d) = OAI.Falconer.descriptorProduct Q ρ m N σ J i B S x w
  t33 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : OAI.PlanarFalconer.PolicyDescriptor), MeasurableSet (OAI.Falconer.descriptorEndpointGood Q ρ m N σ J i b)
  t34 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : OAI.PlanarFalconer.PolicyDescriptor) (p : List (Fin d → Bool)), p.length = OAI.PlanarFalconer.descriptorAnchor b → ∀ {x : OAI.Falconer.Space d}, x ∈ (Q.descendant p).carrier → ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), (x, w) ∈ OAI.Falconer.descriptorEndpointGood Q ρ m N σ J i b ↔ w ∈ OAI.Falconer.descriptorGoodDirections Q ρ m N σ J i p b
  t35 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (P : List (Fin d → Bool)) (b : OAI.PlanarFalconer.PolicyDescriptor), MeasurableSet (OAI.Falconer.descriptorGoodDirections Q ρ m N σ J i P b)
  t36 : ∀ {d : ℕ} {ι : Type 0} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (F : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)) (k : ι → ℕ) (v : (j : ι) → (↑(OAI.Falconer.Sphere d) : Type) → Fin (k j) → OAI.Falconer.Space d), (∀ j ∈ F, Measurable (v j)) → Measurable (Function.uncurry (OAI.Falconer.descriptorJetProduct Q ρ m N σ J i F b S k v))
  t37 : ∀ {d : ℕ} {ι : Type 0} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (F : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)) (k : ι → ℕ) (v : (j : ι) → (↑(OAI.Falconer.Sphere d) : Type) → Fin (k j) → OAI.Falconer.Space d) (X : List (Fin d → Bool)) {x : OAI.Falconer.Space d}, x ∈ (Q.descendant X).carrier → ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), OAI.Falconer.descriptorJetProduct Q ρ m N σ J i F b S k v x w = OAI.Falconer.descriptorJetProduct Q ρ m N σ J i ({j ∈ F | OAI.PlanarFalconer.descriptorAnchor (b j) ≤ X.length}) b S k v (Q.descendant X).center w * OAI.Falconer.descriptorJetProduct Q ρ m N σ J i ({j ∈ F | X.length < OAI.PlanarFalconer.descriptorAnchor (b j)}) b S k v x w
  t38 : ∀ {d : ℕ} {ι : Type 0} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (F : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)) (k : ι → ℕ) (v : (j : ι) → (↑(OAI.Falconer.Sphere d) : Type) → Fin (k j) → OAI.Falconer.Space d) (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), OAI.Falconer.descriptorJetProduct Q ρ m N σ J i F b S k v x w ≠ (0 : ℂ) → ∀ j ∈ F, (x, w) ∈ OAI.Falconer.descriptorEndpointGood Q ρ m N σ J (i + (1 : ℕ)) (b j)
  t39 : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor), MeasurableSet (OAI.Falconer.descriptorPairTests w₀ Q ρ m N σ J i B)
  t40 : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) {A B : Finset OAI.PlanarFalconer.PolicyDescriptor}, A ⊆ B → OAI.Falconer.descriptorPairTests w₀ Q ρ m N σ J i B ⊆ OAI.Falconer.descriptorPairTests w₀ Q ρ m N σ J i A
  t41 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), (∀ b ∈ B, ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ∃ c ∈ S b, Dist.dist w c ≤ OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ)) → ∀ (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), (0 : ℝ) ≤ OAI.Falconer.descriptorProduct Q ρ m N σ J i B S x w ∧ OAI.Falconer.descriptorProduct Q ρ m N σ J i B S x w ≤ (1 : ℝ)
  t42 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), Measurable (Function.uncurry (OAI.Falconer.descriptorProduct Q ρ m N σ J i B S))
  t43 : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), (∀ b ∈ B, ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ∃ c ∈ S b, Dist.dist w c ≤ OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ)) → ∀ {x y : OAI.Falconer.Space d}, OAI.Falconer.descriptorProduct Q ρ m N σ J i B S x (OAI.Falconer.normalizeToSphere w₀ (x - y)) * OAI.Falconer.descriptorProduct Q ρ m N σ J i B S y (OAI.Falconer.normalizeToSphere w₀ (x - y)) ≠ (0 : ℝ) → (x, y) ∈ OAI.Falconer.descriptorPairTests w₀ Q ρ m N σ J (i + (1 : ℕ)) B
  t44 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i p t : ℕ) (P : List (Fin d → Bool)), ∀ w ∈ OAI.Falconer.descriptorGoodDirections Q ρ m N σ J i P (OAI.PlanarFalconer.PolicyDescriptor.projection p t), ((ρ.restrict (Q.descendant P).carrier).prod (ρ.restrict (Q.descendant P).carrier) : Set (OAI.Falconer.Space d × OAI.Falconer.Space d) → ENNReal) {z : OAI.Falconer.Space d × OAI.Falconer.Space d | |Inner.inner ℝ (↑w : OAI.Falconer.Space d) (z.1 - z.2)| ≤ OAI.Falconer.angularTestWidth N σ J i t} ≤ ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ (t - p) * ((2 : ℝ) ^ N) ^ (OAI.Falconer.Regularization.profileDrop m N ((↑d : ℝ) / (2 : ℝ)) p t + (1000 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * σ)) * (ρ : Set (OAI.Falconer.Space d) → ENNReal) (Q.descendant P).carrier ^ (2 : ℕ)
  t45 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {n : ℕ} (v : Fin n → E) (T : E →L[ℝ] E →L[ℝ] ℂ), (OAI.Falconer.directionalLaplacianTrace v : (E →L[ℝ] E →L[ℝ] ℂ) → ℂ) T = ∑ i : Fin n, ((T : E → E →L[ℝ] ℂ) (v i) : E → ℂ) (v i)
  t46 : ∀ {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (v : Fin n → E), (∀ (i : Fin n), ‖v i‖ ≤ (1 : ℝ)) → letI : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℂ) := inferInstance; letI : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℂ) := inferInstance; ‖OAI.Falconer.directionalLaplacianTrace v‖ ≤ (↑n : ℝ)
  t47 : ∀ {a p t : ℕ}, a + t ≤ (2 : ℕ) * p → ((1 : ℝ) / (2 : ℝ) ^ p) ^ (2 : ℕ) / ((1 : ℝ) / (2 : ℝ) ^ a) ≤ (1 : ℝ) / (2 : ℝ) ^ t
  t48 : ∀ {d : ℕ} (μ μ' ν ν' : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure μ'] [MeasureTheory.IsFiniteMeasure ν] [MeasureTheory.IsFiniteMeasure ν'] (M M' P P' v : ℝ) (Ψ : ℝ → ℝ) (b b' c c' : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ) (η θ : (↑(OAI.Falconer.Sphere d) : Type) → ℝ), OAI.Falconer.endpointCapCrossTerm μ μ' ν ν' M M' P P' v Ψ b b' c c' η θ = (M⁻¹ * M'⁻¹ * (P⁻¹ * P'⁻¹)) • OAI.Falconer.expandedCapTerm ((μ.prod μ').prod (ν.prod ν')) v Ψ (fun (x : (OAI.Falconer.Space d × OAI.Falconer.Space d) × OAI.Falconer.Space d × OAI.Falconer.Space d) => x.1.1 - x.1.2) (fun (x : (OAI.Falconer.Space d × OAI.Falconer.Space d) × OAI.Falconer.Space d × OAI.Falconer.Space d) => x.2.1 - x.2.2) (fun (x : (OAI.Falconer.Space d × OAI.Falconer.Space d) × OAI.Falconer.Space d × OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)) => OAI.Falconer.capPairAmplitude η b b' x.1 w) fun (x : (OAI.Falconer.Space d × OAI.Falconer.Space d) × OAI.Falconer.Space d × OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)) => OAI.Falconer.capPairAmplitude θ c c' x.2 w
  t49 : ∀ {d : ℕ} (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (M : ℝ) (b : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ) (m : (↑(OAI.Falconer.Sphere d) : Type) → ℂ) (r : ℝ) (w : (↑(OAI.Falconer.Sphere d) : Type)), OAI.Falconer.endpointTransform ρ M (fun (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)) => m w * b x w) r w = m w * OAI.Falconer.endpointTransform ρ M b r w
  t50 : ∀ {d : ℕ} (μ ν : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν] (M P : ℝ) (b c : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ) (r : ℝ) (w : (↑(OAI.Falconer.Sphere d) : Type)), OAI.Falconer.endpointTransform μ M b r w * Star.star (OAI.Falconer.endpointTransform ν P c r w) = (M⁻¹ * P⁻¹) • ∫ (z : OAI.Falconer.Space d × OAI.Falconer.Space d), Complex.exp (Complex.I * (↑(r * Inner.inner ℝ (↑w : OAI.Falconer.Space d) (z.1 - z.2)) : ℂ)) * (b z.1 w * Star.star (c z.2 w)) ∂μ.prod ν
  t51 : ∀ {d : ℕ} (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] {M C : ℝ}, (0 : ℝ) < M → ∀ (b : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ), (∀ (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖b x w‖ ≤ C) → ∀ (r : ℝ) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖OAI.Falconer.endpointTransform ρ M b r w‖ ≤ C * ρ.real Set.univ / M
  t52 : ∀ {n : ℕ} {f : OAI.Falconer.Space n → ℂ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ∀ (j k : ℕ) (x : OAI.Falconer.Space n), ‖iteratedFDeriv ℝ k (Laplacian.laplacian^[j] f) x‖ ≤ (↑n : ℝ) ^ j * ‖iteratedFDeriv ℝ (k + (2 : ℕ) * j) f x‖
  t53 : ∀ {n : ℕ} {w t : OAI.Falconer.Space (n + (2 : ℕ))}, ‖w‖ = (1 : ℝ) → ‖t‖ = (1 : ℝ) → Inner.inner ℝ w t = (0 : ℝ) → ∃ (e : OAI.Falconer.Space (n + (2 : ℕ)) ≃ₗᵢ[ℝ] OAI.Falconer.Space (n + (2 : ℕ))), (e : OAI.Falconer.Space (n + (2 : ℕ)) → OAI.Falconer.Space (n + (2 : ℕ))) (OAI.Falconer.chartPole n) = w ∧ (e : OAI.Falconer.Space (n + (2 : ℕ)) → OAI.Falconer.Space (n + (2 : ℕ))) (OAI.Falconer.chartAxis n) = t
  t54 : ∀ {d : ℕ} {X : Type 0} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ] (v : ℝ) (Ψ : ℝ → ℝ) {W : ℝ}, (0 : ℝ) ≤ W → (∀ (t : ℝ), Ψ t ≤ W) → (∀ (t : ℝ), (4 : ℝ) < t → Ψ t = (0 : ℝ)) → ∀ (v₁ v₂ : X → OAI.Falconer.Space d), Measurable v₁ → Measurable v₂ → ∀ (b₁ b₂ : X → (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable (Function.uncurry b₁) → Measurable (Function.uncurry b₂) → ∀ {B₁ B₂ : ℝ}, (0 : ℝ) ≤ B₁ → (∀ (x : X) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖b₁ x w‖ ≤ B₁) → (∀ (x : X) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖b₂ x w‖ ≤ B₂) → OAI.Falconer.expandedCapTerm μ v Ψ v₁ v₂ b₁ b₂ = ∫ (p : ((↑(OAI.Falconer.Sphere d) : Type) × (↑(OAI.Falconer.Sphere d) : Type)) × X), ∫ (r : ℝ), b₁ p.2 p.1.1 * b₂ p.2 p.1.2 * Complex.exp (Complex.I * (↑(r * (Inner.inner ℝ (↑p.1.1 : OAI.Falconer.Space d) (v₁ p.2) + Inner.inner ℝ (↑p.1.2 : OAI.Falconer.Space d) (v₂ p.2))) : ℂ)) ∂OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ ∂((OAI.Falconer.sphereMeasure d).prod (OAI.Falconer.sphereMeasure d)).prod μ
  t55 : ∀ {n : ℕ} (x : OAI.Falconer.Space n) (u : ℝ), (↑(OAI.Falconer.gnomonicChart (OAI.Falconer.coordinateJoin x u)) : OAI.Falconer.Space (n + (1 : ℕ) + (1 : ℕ))) = OAI.Falconer.normalizedLine (OAI.Falconer.chartPole n + OAI.Falconer.transverseLift x) (OAI.Falconer.chartAxis n) u
  t56 : OAI.Falconer.PublishedGnomonicSurface → ∀ {n : ℕ}, (2 : ℕ) ≤ n → ∀ (f : (↑(OAI.Falconer.Sphere (n + (1 : ℕ))) : Type) → ℂ), Measurable f → (∀ w ∉ OAI.Falconer.northHemisphere n, f w = (0 : ℂ)) → ∫ (w : (↑(OAI.Falconer.Sphere (n + (1 : ℕ))) : Type)), f w ∂OAI.Falconer.sphereMeasure (n + (1 : ℕ)) = ∫ (x : OAI.Falconer.Space n), OAI.Falconer.gnomonicDensity x • f (OAI.Falconer.gnomonicChart x)
  t57 : ∀ {d : ℕ} (a v : ℝ) (Ψ : ℝ → ℝ) [MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ)] (U V : ℝ × (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable U → Measurable V → ∀ (m n : (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable m → Measurable n → ∀ {B C D E : ℝ}, (0 : ℝ) ≤ B → (0 : ℝ) ≤ C → (0 : ℝ) ≤ D → (0 : ℝ) ≤ E → (∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖m w‖ ≤ B) → (∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖n w‖ ≤ C) → (∀ (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)), ‖U z‖ ≤ D) → (∀ (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)), ‖V z‖ ≤ E) → (OAI.Falconer.independentAngularEnergy a v Ψ (fun (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)) => m z.2 * U z) fun (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)) => n z.2 * V z) ≤ B ^ (2 : ℕ) * C ^ (2 : ℕ) * OAI.Falconer.independentAngularEnergy a v Ψ U V
  t58 : ∀ {d : ℕ} (v : ℝ) (Ψ : ℝ → ℝ) [MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ)] (U V : ℝ × (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable U → Measurable V → ∀ {C D : ℝ}, (0 : ℝ) ≤ C → (0 : ℝ) ≤ D → (∀ (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)), ‖U z‖ ≤ C) → (∀ (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)), ‖V z‖ ≤ D) → MeasureTheory.Integrable (fun (r : ℝ) => OAI.Falconer.sphereMoment U r * OAI.Falconer.sphereMoment V r) (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ)
  t59 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] (e : E ≃ₗᵢ[ℝ] E) (x v : E), Inner.inner ℝ ((e : E → E) x) v = Inner.inner ℝ x ((e.symm : E → E) v)
  t60 : ∀ {P : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace ℝ P] {n : ℕ} {F : P × OAI.Falconer.Space n → ℂ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F → ∀ (j : ℕ) (p : P) (x : OAI.Falconer.Space n), (OAI.Falconer.directionalLaplacian (OAI.Falconer.verticalDirections n))^[j] F (p, x) = Laplacian.laplacian^[j] (fun (y : OAI.Falconer.Space n) => F (p, y)) x
  t61 : ∀ {d : ℕ} (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (M : ℝ) (b : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable (Function.uncurry b) → Measurable fun (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)) => OAI.Falconer.endpointTransform ρ M b z.1 z.2
  t62 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : OAI.PlanarFalconer.PolicyDescriptor) (S : Finset (↑(OAI.Falconer.Sphere d) : Type)) (k : ℕ) (v : Fin k → OAI.Falconer.Space d) (x : OAI.Falconer.Space d), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.normalizedAmbientDescriptorJet Q ρ m N σ J i b S k v x)
  t63 : ∀ (d K L : ℕ), ∃ (A : ℝ), (1 : ℝ) ≤ A ∧ ∀ {ι : Type 0} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (F : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)) (k : ι → ℕ) (v : (j : ι) → Fin (k j) → OAI.Falconer.Space d), (∀ j ∈ F, ∀ w ∈ S (b j), ∀ z ∈ S (b j), w ≠ z → OAI.Falconer.descriptorMaskRadius N σ (b j) / (2 : ℝ) ≤ Dist.dist w z) → ∑ j ∈ F, k j ≤ K → (∀ j ∈ F, ∀ (t : Fin (k j)), ‖v j t‖ ≤ (1 : ℝ)) → ∀ (D : ℝ), (1 : ℝ) ≤ D → (∀ j ∈ F, (OAI.Falconer.descriptorMaskRadius N σ (b j))⁻¹ ≤ D) → ∀ (x z : OAI.Falconer.Space d), ∀ t ≤ L, ‖iteratedFDeriv ℝ t (fun (w : OAI.Falconer.Space d) => ∏ j ∈ F, OAI.Falconer.normalizedAmbientDescriptorJet Q ρ m N σ J i (b j) (S (b j)) (k j) (v j) x w) z‖ ≤ A ^ K * ((↑F.card : ℝ) * A * D) ^ t
  t64 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] (e : E ≃ₗᵢ[ℝ] E) (a t : E) (u : ℝ), OAI.Falconer.normalizedLine ((e : E → E) a) ((e : E → E) t) u = (e : E → E) (OAI.Falconer.normalizedLine a t u)
  t65 : ∀ {P : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace ℝ P] {n : ℕ} {F : P × OAI.Falconer.Space n → ℂ} {p : P} {x : OAI.Falconer.Space n}, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (p, x) → ∀ (j : ℕ), ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun (z : P × OAI.Falconer.Space n) => Laplacian.laplacian^[j] (fun (y : OAI.Falconer.Space n) => F (z.1, y)) z.2) (p, x)
  t66 : OAI.PlanarFalconer.PublishedPlanarRadialMoment → ∀ (E : Set (OAI.Falconer.Space (2 : ℕ))), IsCompact E → (1 : ENNReal) < dimH E → (0 : ENNReal) < (MeasureTheory.MeasureSpace.volume : Set ℝ → ENNReal) (OAI.Falconer.distanceSet E)
  t67 : ∀ (A : ℕ → ℝ) {N q a t : ℕ}, (0 : ℕ) < q → t ≤ N → ∀ {b : OAI.PlanarFalconer.PolicyDescriptor}, b ∈ OAI.PlanarFalconer.policyDescriptorList A N q a t → OAI.Falconer.descriptorValid N b
  t68 : ∀ {P : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace ℝ P] {n : ℕ} {F : P × OAI.Falconer.Space n → ℂ} {p : P}, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (p, (0 : OAI.Falconer.Space n)) → ∀ (j : ℕ), ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun (q : P) => OAI.Falconer.quadraticJetCoefficient j fun (u : OAI.Falconer.Space n) => F (q, u)) p
  t69 : ∀ {n : ℕ} (a : OAI.Falconer.Space n → ℂ), OAI.Falconer.quadraticJetCoefficient (0 : ℕ) a = OAI.Falconer.sphereStationaryConstant n * a (0 : OAI.Falconer.Space n)
  t70 : ∀ (n m : ℕ), ∃ (H : ℝ), (0 : ℝ) ≤ H ∧ ∀ (δ : ℝ), (0 : ℝ) < δ → δ ≤ (1 : ℝ) → ∃ (S : Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) (η : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type) → (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type) → ℝ), (↑S.card : ℝ) ≤ ((4 : ℝ) / δ + (1 : ℝ)) ^ (n + (2 : ℕ)) ∧ (∀ (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), (↑{c ∈ S | Dist.dist w c ≤ δ}.card : ℝ) ≤ (5 : ℝ) ^ (n + (2 : ℕ))) ∧ (∀ (c : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), Measurable (η c)) ∧ (∀ (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), ∑ c ∈ S, η c w = (1 : ℝ)) ∧ (∀ c ∈ S, ∀ (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), (0 : ℝ) ≤ η c w ∧ η c w ≤ (1 : ℝ)) ∧ (∀ c ∈ S, ∀ (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), η c w ≠ (0 : ℝ) → ‖(↑w : OAI.Falconer.Space (n + (2 : ℕ))) - (↑c : OAI.Falconer.Space (n + (2 : ℕ)))‖ ≤ δ) ∧ (∀ (c : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) (e : OAI.Falconer.Space (n + (2 : ℕ)) ≃ₗᵢ[ℝ] OAI.Falconer.Space (n + (2 : ℕ))) (y : OAI.Falconer.Space n), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.rotatedChartAmplitude e (fun (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) => (↑(η c w) : ℂ)) y)) ∧ ∀ (c : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) (e : OAI.Falconer.Space (n + (2 : ℕ)) ≃ₗᵢ[ℝ] OAI.Falconer.Space (n + (2 : ℕ))) (y : OAI.Falconer.Space n), ‖y‖ ≤ (1 : ℝ) → ∀ u ∈ Set.Icc (-1 : ℝ) (1 : ℝ), ∀ k ≤ m, ‖iteratedDeriv k (OAI.Falconer.rotatedChartAmplitude e (fun (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) => (↑(η c w) : ℂ)) y) u‖ ≤ H * δ⁻¹ ^ k
  t71 : ∀ {X : Type 0} [inst : MeasurableSpace X] (φ : SchwartzMap ℝ ℂ) (Ψ : ℝ → ℝ), (∀ (u : ℝ), (φ : ℝ → ℂ) u = (↑(Ψ u) : ℂ)) → Measurable Ψ → (∀ (u : ℝ), (0 : ℝ) ≤ Ψ u) → (∀ u ≤ (0 : ℝ), Ψ u = (0 : ℝ)) → ∀ {α : ℝ}, (0 : ℝ) < α → ∀ (T : ℝ), ∃ (C : ℝ), (0 : ℝ) < C ∧ ∀ (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ] (R : ℝ), (1 : ℝ) ≤ R → ∀ (v : ℝ) (A : X → ℂ) (s : X → ℝ) (B : ℝ), (0 : ℝ) ≤ B → (∀ (x : X), ‖A x‖ ≤ B) → (∀ (x : X), A x ≠ (0 : ℂ) → (2 : ℝ) * Real.pi * R ^ α ≤ (2 : ℝ) ^ v * |s x|) → ‖∫ (x : X), ∫ (r : ℝ), A x * Complex.exp (Complex.I * (↑(r * s x) : ℂ)) ∂OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ ∂μ‖ ≤ B * C * μ.real Set.univ * R ^ (-T)
  t72 : ∀ {X : Type 0} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X) (f g : X → ℝ), MeasureTheory.Integrable (fun (x : X) => f x ^ (2 : ℕ)) μ → MeasureTheory.Integrable (fun (x : X) => g x ^ (2 : ℕ)) μ → MeasureTheory.Integrable (fun (x : X) => f x * g x) μ → (∫ (x : X), f x * g x ∂μ) ^ (2 : ℕ) ≤ (∫ (x : X), f x ^ (2 : ℕ) ∂μ) * ∫ (x : X), g x ^ (2 : ℕ) ∂μ
  t73 : ∀ {n : ℕ} (e : OAI.Falconer.Space (n + (2 : ℕ)) ≃ₗᵢ[ℝ] OAI.Falconer.Space (n + (2 : ℕ))) (y : OAI.Falconer.Space n), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.rotatedChartCurve e y)
  t74 : OAI.Falconer.PublishedGnomonicSurface → ∀ (n m : ℕ), (1 : ℕ) ≤ n → ∃ (A : ℝ), (0 : ℝ) ≤ A ∧ ∀ (e : OAI.Falconer.Space (n + (2 : ℕ)) ≃ₗᵢ[ℝ] OAI.Falconer.Space (n + (2 : ℕ))) (v : OAI.Falconer.Space (n + (2 : ℕ))) (b : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type) → ℂ), Measurable b → (∀ (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), OAI.Falconer.sphereMap e.symm w ∉ OAI.Falconer.northHemisphere (n + (1 : ℕ)) → b w = (0 : ℂ)) → (∀ (y : OAI.Falconer.Space n), (1 : ℝ) < ‖y‖ → ∀ (u : ℝ), OAI.Falconer.rotatedChartAmplitude e b y u = (0 : ℂ)) → (∀ (y : OAI.Falconer.Space n), ‖y‖ ≤ (1 : ℝ) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.rotatedChartAmplitude e b y)) → (∀ (y : OAI.Falconer.Space n), ‖y‖ ≤ (1 : ℝ) → tsupport (OAI.Falconer.rotatedChartAmplitude e b y) ⊆ Set.Icc (-1 : ℝ) (1 : ℝ)) → ∀ (M C D Λ τ : ℝ), (0 : ℝ) ≤ C → (1 : ℝ) ≤ D → (0 : ℝ) < Λ → (0 : ℝ) < τ → (∀ (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), ‖b w‖ ≤ M) → ‖v‖ ≤ τ * D → (∀ (y : OAI.Falconer.Space n), ‖y‖ ≤ (1 : ℝ) → ∀ u ∈ tsupport (OAI.Falconer.rotatedChartAmplitude e b y), τ ≤ |deriv (fun (x : ℝ) => Inner.inner ℝ (OAI.Falconer.normalizedLine (OAI.Falconer.chartPole n + OAI.Falconer.transverseLift y) (OAI.Falconer.chartAxis n) x) ((e.symm : OAI.Falconer.Space (n + (2 : ℕ)) → OAI.Falconer.Space (n + (2 : ℕ))) v)) u|) → (∀ k ≤ m, ∀ (y : OAI.Falconer.Space n), ‖y‖ ≤ (1 : ℝ) → ∀ u ∈ tsupport (OAI.Falconer.rotatedChartAmplitude e b y), ‖iteratedDeriv k (OAI.Falconer.rotatedChartAmplitude e b y) u‖ ≤ C * D ^ k) → ‖∫ (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), Complex.exp (Complex.I * (↑Λ : ℂ) * (↑(Inner.inner ℝ (↑w : OAI.Falconer.Space (n + (2 : ℕ))) v) : ℂ)) * b w ∂OAI.Falconer.sphereMeasure (n + (2 : ℕ))‖ ≤ A * C * (D / (Λ * τ)) ^ m
  t75 : ∀ {d : ℕ} (Λ : ℝ) (v : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖OAI.Falconer.sphereOscillator Λ v w‖ = (1 : ℝ)
  t76 : ∀ (n : ℕ), OAI.Falconer.sphereStationaryConstant n ≠ (0 : ℂ)
  t77 : ∀ {d : ℕ} (U V : (↑(OAI.Falconer.Sphere d) : Type) → ℂ) (ψ : (↑(OAI.Falconer.Sphere d) : Type) → ℝ), Measurable U → Measurable V → (∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), |ψ w| ≤ (1 : ℝ)) → ∀ {C D : ℝ}, (0 : ℝ) ≤ C → (0 : ℝ) ≤ D → (∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖U w‖ ≤ C) → (∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖V w‖ ≤ D) → ‖∫ (w : (↑(OAI.Falconer.Sphere d) : Type)), ψ w • (U w * Star.star (V w)) ∂OAI.Falconer.sphereMeasure d‖ ^ (2 : ℕ) ≤ (∫ (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖U w‖ ^ (2 : ℕ) ∂OAI.Falconer.sphereMeasure d) * ∫ (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖V w‖ ^ (2 : ℕ) ∂OAI.Falconer.sphereMeasure d
  t78 : ∀ {n : ℕ} (x : OAI.Falconer.Space n), Inner.inner ℝ (OAI.Falconer.transverseLift x) (OAI.Falconer.chartAxis n) = (0 : ℝ)
  t79 : ∀ {n : ℕ} (x : OAI.Falconer.Space n), ‖OAI.Falconer.transverseLift x‖ = ‖x‖
  t80 : ∀ {d : ℕ} {σ : ℝ}, (0 : ℝ) < σ → ∀ {J : ℕ}, (0 : ℕ) < J → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (Q : OAI.Falconer.DyadicCube d), Q.side = (1 : ℝ) → ∀ (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (m : ℝ → ℝ) (b : OAI.PlanarFalconer.PolicyDescriptor), OAI.Falconer.descriptorValid N b → ∀ (i : ℕ) (x : OAI.Falconer.Space d) (w u : (↑(OAI.Falconer.Sphere d) : Type)), Dist.dist w u ≤ OAI.Falconer.angularTestRadius N σ (OAI.PlanarFalconer.descriptorLength b) → (x, w) ∈ OAI.Falconer.descriptorEndpointGood Q ρ m N σ J i b → (x, u) ∈ OAI.Falconer.descriptorEndpointGood Q ρ m N σ J (i + (1 : ℕ)) b
  t81 : ∀ {d : ℕ} {σ : ℝ}, (0 : ℝ) < σ → ∀ {J : ℕ}, (0 : ℕ) < J → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (Q : OAI.Falconer.DyadicCube d), Q.side = (1 : ℝ) → ∀ (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (m : ℝ → ℝ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor), (∀ b ∈ B, OAI.Falconer.descriptorValid N b) → ∀ (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), (∀ b ∈ B, ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ∃ c ∈ S b, Dist.dist w c ≤ OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ)) → ∀ (i : ℕ), ∀ x ∈ Q.carrier, ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), (∀ b ∈ B, (x, w) ∈ OAI.Falconer.descriptorEndpointGood Q ρ m N σ J i b) → OAI.Falconer.descriptorProduct Q ρ m N σ J i B S x w = (1 : ℝ)
  t82 : ∀ {σ : ℝ}, (0 : ℝ) < σ → ∀ {J : ℕ}, (0 : ℕ) < J → ∀ (C K : ℝ), (0 : ℝ) ≤ K → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (a p t : ℕ), a + t ≤ (2 : ℕ) * p → ∀ i ≤ J, C / (2 : ℝ) ^ t + K * (((1 : ℝ) / (2 : ℝ) ^ p) ^ (2 : ℕ) / ((1 : ℝ) / (2 : ℝ) ^ a)) ≤ OAI.Falconer.angularTestWidth N σ J i t
  t83 : ∀ {P : Type 0} [NormedAddCommGroup P] {n : ℕ} (i : Fin n), ‖OAI.Falconer.verticalDirections (P := P) n i‖ ≤ (1 : ℝ)
  t84 : ∀ {N : ℕ} {sig : ℝ} {s : OAI.PlanarFalconer.BranchState}, OAI.PlanarFalconer.BranchState.Valid N sig s → s.start ≤ s.finish ∧ s.finish ≤ N
  t85 : ∀ {A : ℕ → ℝ} {N q : ℕ} {sig : ℝ} {s u : OAI.PlanarFalconer.BranchState} {label : OAI.PlanarFalconer.BranchLabel}, OAI.PlanarFalconer.BranchStep A N q sig s label u → (0 : ℕ) < q → OAI.PlanarFalconer.BranchState.Valid N sig s → s.start ≤ u.start ∧ u.finish ≤ s.finish
  t86 : ∀ {A : ℕ → ℝ} {N q : ℕ} {sig : ℝ} {s u : OAI.PlanarFalconer.BranchState} {label : OAI.PlanarFalconer.BranchLabel}, OAI.PlanarFalconer.BranchStep A N q sig s label u → s.start + (100 : ℕ) * q < s.finish
  t87 : ∀ {A : ℕ → ℝ} {N q : ℕ} {sig : ℝ} {s u : OAI.PlanarFalconer.BranchState} {label : OAI.PlanarFalconer.BranchLabel}, OAI.PlanarFalconer.BranchStep A N q sig s label u → (0 : ℕ) < q → OAI.PlanarFalconer.BranchState.Valid N sig s → sig * (↑N : ℝ) ≤ (↑q : ℝ) → u.finish < u.start + (10 : ℕ) * q → OAI.PlanarFalconer.branchCost A s label u = (0 : ℝ)
  t88 : ∀ {A : ℕ → ℝ} {N q n : ℕ} {sig : ℝ} (b : OAI.PlanarFalconer.PolicyBranch A N q sig n), (0 : ℕ) < q → sig * (↑N : ℝ) ≤ (↑q : ℝ) → (b.state n).start + (10 : ℕ) * q ≤ (b.state n).finish → ∑ j ∈ Finset.range n, OAI.PlanarFalconer.branchCost A (b.state j) (b.label j) (b.state (j + (1 : ℕ))) ≤ OAI.PlanarFalconer.potential A (b.state n).start (b.state n).finish ((10 : ℕ) * q) - OAI.PlanarFalconer.potential A (b.state (0 : ℕ)).start (b.state (0 : ℕ)).finish ((10 : ℕ) * q)
  t89 : ∀ {A : ℕ → ℝ} {N q n : ℕ} {sig : ℝ} (b : OAI.PlanarFalconer.PolicyBranch A N q sig n) (lam eps : ℝ), (0 : ℝ) < b.weight lam eps
  t90 : ∀ {A : ℕ → ℝ} {N q : ℕ} {sig : ℝ} (b : OAI.PlanarFalconer.PolicyBranch A N q sig (0 : ℕ)) (lam eps : ℝ), b.weight lam eps = (1 : ℝ)
  t91 : ∀ (τ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure τ] (f : ℝ → ℂ), MeasureTheory.LocallyIntegrable f MeasureTheory.MeasureSpace.volume → (∀ (g : ℝ → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → HasCompactSupport g → ∫ (x : ℝ), (↑(g x) : ℂ) ∂τ = ∫ (x : ℝ), g x • f x) → τ.AbsolutelyContinuous MeasureTheory.MeasureSpace.volume
  t92 : ∀ (A : ℕ → ℝ) {N q a₀ t₀ a v : ℕ} {sig : ℝ}, (0 : ℝ) ≤ sig → (0 : ℕ) < q → ⌈(10 : ℝ) * sig * (↑N : ℝ)⌉₊ < q → sig * (↑N : ℝ) ≤ (↑q : ℝ) → (10 : ℝ) * sig * (↑N : ℝ) ≤ (↑q : ℝ) → (↑t₀ : ℝ) ≤ (↑v : ℝ) + sig * (↑N : ℝ) → a + (100 : ℕ) * q < v → v - (2 : ℕ) * OAI.PlanarFalconer.sourceFarBuffer N ((OAI.PlanarFalconer.remainingPolicyDescriptors A N q a₀ t₀ a).sup OAI.PlanarFalconer.descriptorLength) sig ≤ a → ∃ (d : OAI.PlanarFalconer.PolicyDescriptor), OAI.PlanarFalconer.DirectPolicyWitness A N q a₀ t₀ a v sig d
  t93 : ∀ {f : ℝ → ℂ} {C S R d₁ d₂ s₁ s₂ : ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → tsupport f ⊆ Set.Icc (1 / 4 : ℝ) (4 : ℝ) → (0 : ℝ) ≤ C → (0 : ℝ) ≤ S → (0 : ℝ) ≤ R → (0 : ℝ) ≤ d₁ → (0 : ℝ) ≤ d₂ → s₁ = (1 : ℝ) ∨ s₁ = (-1 : ℝ) → s₂ = (1 : ℝ) ∨ s₂ = (-1 : ℝ) → (∀ (t : ℝ), ‖f t‖ ≤ C * S) → (∀ (t : ℝ), ‖iteratedDeriv (2 : ℕ) f t‖ ≤ C * S) → ‖OAI.PlanarFalconer.radialPhaseIntegral f (R * (s₁ * d₁ + s₂ * d₂))‖ ≤ (15 : ℝ) * C * S / ((1 : ℝ) + R * |d₁ - d₂|) ^ (2 : ℕ)
  t94 : ∀ (v : ℝ) {Ψ : ℝ → ℝ}, Measurable Ψ → (∀ (t : ℝ), (0 : ℝ) ≤ Ψ t) → (∀ (t : ℝ), Ψ t ≠ (0 : ℝ) → t ∈ Set.Ioo (1 / 4 : ℝ) (4 : ℝ)) → ∀ {W : ℝ}, (0 : ℝ) ≤ W → (∀ (t : ℝ), Ψ t ≤ W) → ∀ (A B E F : ℝ → ℂ), Measurable A → Measurable B → Measurable E → Measurable F → ∀ {C ε : ℝ}, (0 : ℝ) ≤ C → (0 : ℝ) ≤ ε → (∀ (r : ℝ), ‖A r‖ ≤ C) → (∀ (r : ℝ), ‖B r‖ ≤ C) → (∀ (r : ℝ), Ψ (r / (2 : ℝ) ^ v) ≠ (0 : ℝ) → ‖A r - E r‖ ≤ ε) → (∀ (r : ℝ), Ψ (r / (2 : ℝ) ^ v) ≠ (0 : ℝ) → ‖B r - F r‖ ≤ ε) → ‖(((2 : ℝ) ^ v)⁻¹ • ∫ (r : ℝ), Ψ (r / (2 : ℝ) ^ v) • (A r * B r)) - ((2 : ℝ) ^ v)⁻¹ • ∫ (r : ℝ), Ψ (r / (2 : ℝ) ^ v) • (E r * F r)‖ ≤ (4 : ℝ) * W * (ε * ((2 : ℝ) * C + ε))
  t95 : OAI.PlanarFalconer.binKernelConstant ≠ ⊤
  t96 : ∀ (μ : MeasureTheory.Measure ℝ) (w : ℝ), OAI.PlanarFalconer.binL2Norm μ w * OAI.PlanarFalconer.binL2Norm μ w = ∑' (j : ℤ), (μ : Set ℝ → ENNReal) (OAI.PlanarFalconer.realBin w j) ^ (2 : ℕ)
  t97 : ∀ (A : ℕ → ℝ) (lam sig eps : ℝ) (state : ℕ → OAI.PlanarFalconer.BranchState) (label : ℕ → OAI.PlanarFalconer.BranchLabel) (n : ℕ), ∑ j ∈ Finset.range n, OAI.PlanarFalconer.branchExponent A lam sig eps (state j) (label j) (state (j + (1 : ℕ))) = (2 : ℝ) * A (state (0 : ℕ)).start - (2 : ℝ) * A (state n).start + ∑ j ∈ Finset.range n, OAI.PlanarFalconer.branchCost A (state j) (label j) (state (j + (1 : ℕ))) + (↑(OAI.PlanarFalconer.branchNonlowCount label n) : ℝ) * ((4000 : ℝ) * (lam + sig)) + (↑n : ℝ) * eps
  t98 : ∀ (μ ν : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν] (A : ℝ), MeasureTheory.Integrable (fun (r : ℝ) => ‖MeasureTheory.charFun μ (A * r)‖ ^ (2 : ℕ)) ν
  t99 : ∀ {d₁ d₂ : ℝ} {a h : ℕ}, Max.max d₁ d₂ ≤ (2 : ℝ) * (2 : ℝ) ^ (-(↑a : ℝ)) → (16 : ℝ) * (2 : ℝ) ^ (-(↑h : ℝ)) < Max.max d₁ d₂ → Max.max d₁ d₂ ≤ (2 : ℝ) * d₁ → Max.max d₁ d₂ ≤ (2 : ℝ) * d₂ → ∃ (b : ℕ), a + (9 : ℕ) ≤ b ∧ b ≤ h + (5 : ℕ) ∧ ((256 : ℝ) * (2 : ℝ) ^ (-(↑b : ℝ)) < d₁ ∧ d₁ ≤ (1024 : ℝ) * (2 : ℝ) ^ (-(↑b : ℝ))) ∧ (256 : ℝ) * (2 : ℝ) ^ (-(↑b : ℝ)) < d₂ ∧ d₂ ≤ (1024 : ℝ) * (2 : ℝ) ^ (-(↑b : ℝ))
  t100 : ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] {A : ℝ}, (0 : ℝ) < A → ENNReal.ofReal (∫ (r : ℝ) in Set.Icc (-A) A, ‖MeasureTheory.charFun μ r‖ ^ (2 : ℕ)) ≤ ENNReal.ofReal ((32 : ℝ) * A) * ∫⁻ (z : ℝ × ℝ), ENNReal.ofReal ((1 : ℝ) / ((1 : ℝ) + A * |z.1 - z.2|) ^ (2 : ℕ)) ∂μ.prod μ
  t101 : ∀ {X : Type 0} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X) (f : X → ℝ), (∀ (x : X), (0 : ℝ) ≤ f x) → ∀ {p : ℝ}, (0 : ℝ) < p → MeasureTheory.eLpNorm' f p μ ^ p = ∫⁻ (x : X), ENNReal.ofReal (f x) ^ p ∂μ
  t102 : ∀ {ι : Type 0} (S : Finset ι) (α β : ι → MeasureTheory.Measure ℝ) [∀ (i : ι), MeasureTheory.IsFiniteMeasure (α i)] [∀ (i : ι), MeasureTheory.IsFiniteMeasure (β i)] (w : ℝ) (E : Set (ℝ × ℝ)) (F : ENNReal), (∀ i ∈ S, OAI.PlanarFalconer.binL2Norm (α i) w ^ (2 : ℕ) ≤ F * (β i : Set ℝ → ENNReal) Set.univ ^ (2 : ℕ)) → (∀ i ∈ S, ∀ j ∈ S, (∃ (k : ℤ), (α i : Set ℝ → ENNReal) (OAI.PlanarFalconer.realBin w k) ≠ (0 : ENNReal) ∧ (α j : Set ℝ → ENNReal) (OAI.PlanarFalconer.realBin w k) ≠ (0 : ENNReal)) → ((β i).prod (β j) : Set (ℝ × ℝ) → ENNReal) E = (β i : Set ℝ → ENNReal) Set.univ * (β j : Set ℝ → ENNReal) Set.univ) → OAI.PlanarFalconer.binL2Norm (∑ i ∈ S, α i) w ^ (2 : ℕ) ≤ F * ((∑ i ∈ S, β i).prod (∑ i ∈ S, β i) : Set (ℝ × ℝ) → ENNReal) E
  t103 : ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] {a t N : ℕ}, a ≤ t → t ≤ N → ∀ {B : ℝ}, (0 : ℝ) ≤ B → (2 : ℝ) ^ (-(↑a : ℝ)) * ∫ (r : ℝ) in Set.Icc (-(2 : ℝ) ^ a) ((2 : ℝ) ^ a), ‖MeasureTheory.charFun μ r‖ ^ (2 : ℕ) ≤ B → (∀ v ∈ Finset.Ioc a t, (2 : ℝ) ^ (-(↑a : ℝ)) * ∫ (r : ℝ) in Set.Icc ((2 : ℝ) ^ ((↑v : ℝ) - (1 : ℝ))) ((2 : ℝ) ^ v), ‖MeasureTheory.charFun μ r‖ ^ (2 : ℕ) ≤ B) → (2 : ℝ) ^ (-(↑a : ℝ)) * ∫ (r : ℝ) in Set.Icc (-(2 : ℝ) ^ t) ((2 : ℝ) ^ t), ‖MeasureTheory.charFun μ r‖ ^ (2 : ℕ) ≤ ((1 : ℝ) + (2 : ℝ) * (↑N : ℝ)) * B
  t104 : ∃ (C : ℝ), (0 : ℝ) < C ∧ ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] (A : ℝ), (0 : ℝ) < A → A * (μ.prod μ).real {z : ℝ × ℝ | |z.1 - z.2| ≤ (100 : ℝ) / A} ≤ C * ∫ (r : ℝ) in Set.Icc (-A) A, ‖MeasureTheory.charFun μ r‖ ^ (2 : ℕ)
  t105 : ∀ {α : Type 0} {β : Type 0} {ι : Type 0} {κ : Type 0} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β] (S : Finset ι) (T : Finset κ) (μ : ι → MeasureTheory.Measure α) (ν : κ → MeasureTheory.Measure β) [∀ (i : ι), MeasureTheory.IsFiniteMeasure (μ i)] [∀ (j : κ), MeasureTheory.IsFiniteMeasure (ν j)], (∑ i ∈ S, μ i).prod (∑ j ∈ T, ν j) = ∑ i ∈ S, ∑ j ∈ T, (μ i).prod (ν j)
  t106 : ∀ {α : Type 0} {ι : Type 0} [inst : MeasurableSpace α] (S : Finset ι) (μ : ι → MeasureTheory.Measure α) (A : Set α), (∑ i ∈ S, μ i).restrict A = ∑ i ∈ S, (μ i).restrict A
  t107 : ∀ (α β : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure α] [MeasureTheory.IsFiniteMeasure β] {K L : Set OAI.PlanarFalconer.Plane}, IsCompact K → IsCompact L → Disjoint K L → (∀ᵐ (z : OAI.PlanarFalconer.Plane) ∂α, z ∈ K) → (∀ᵐ (z : OAI.PlanarFalconer.Plane) ∂β, z ∈ L) → ∀ {s t p q : ℝ}, p.HolderConjugate q → p < (2 : ℝ) → (1 : ℝ) < s → s < (2 : ℝ) → ((2 : ℝ) - s) * p < t → t < (2 : ℝ) - p → OAI.PlanarFalconer.rieszEnergy α s < ⊤ → OAI.PlanarFalconer.rieszEnergy β t < ⊤ → ∫⁻ (x : OAI.PlanarFalconer.Plane), OAI.PlanarFalconer.sourceDensityNorm p (MeasureTheory.Measure.map (OAI.PlanarFalconer.sourceRadialUnit x) α) ^ p ∂β < ⊤
  t108 : ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] (v : ℕ), ∫ (r : ℝ) in Set.Icc ((2 : ℝ) ^ ((↑v : ℝ) - (1 : ℝ))) ((2 : ℝ) ^ v), ‖MeasureTheory.charFun μ r‖ ^ (2 : ℕ) ≤ ∫ (r : ℝ) in Set.Icc (-(2 : ℝ) ^ v) ((2 : ℝ) ^ v), ‖MeasureTheory.charFun μ r‖ ^ (2 : ℕ)
  t109 : ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] (v : ℕ), ∫ (r : ℝ) in Set.Icc ((2 : ℝ) ^ ((↑v : ℝ) - (1 : ℝ))) ((2 : ℝ) ^ v), ‖MeasureTheory.charFun μ r‖ ^ (2 : ℕ) ≤ ∫ (r : ℝ) in Set.Icc ((2 : ℝ) ^ ((↑v : ℝ) - (1 : ℝ))) ((2 : ℝ) ^ ((↑v : ℝ) + (1 : ℝ))), ‖MeasureTheory.charFun μ r‖ ^ (2 : ℕ)
  t110 : ∀ {X : Type 0} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X) (F : X → ENNReal), Measurable F → ∀ {r q : ℝ}, r.HolderConjugate q → (∫⁻ (x : X), F x ∂μ) ^ r ≤ (μ : Set X → ENNReal) Set.univ ^ (r - (1 : ℝ)) * ∫⁻ (x : X), F x ^ r ∂μ
  t111 : ∀ {dlarge dsmall t s : ℝ}, (2 : ℝ) * dsmall ≤ dlarge → |t| ≤ dsmall → s = (1 : ℝ) ∨ s = (-1 : ℝ) → dlarge / (2 : ℝ) ≤ |s * dlarge + t|
  t112 : ∀ {f : ℝ → ℂ} {a b C xi : ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → tsupport f ⊆ Set.Icc a b → a ≤ b → xi ≠ (0 : ℝ) → ∀ (n : ℕ), (∀ (s : ℝ), ‖iteratedDeriv n f s‖ ≤ C) → ‖OAI.PlanarFalconer.radialPhaseIntegral f xi‖ ≤ C * (b - a) / |xi| ^ n
  t113 : ∀ {Ψ : ℝ → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ → (∀ (t : ℝ), Ψ t ≠ (0 : ℝ) → t ∈ Set.Ioo (1 / 4 : ℝ) (4 : ℝ)) → ∀ (p : ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.PlanarFalconer.radialStationaryProfile Ψ p)
  t114 : ∀ {Ψ : ℝ → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ → (∀ (t : ℝ), Ψ t ≠ (0 : ℝ) → t ∈ Set.Ioo (1 / 4 : ℝ) (4 : ℝ)) → ∀ (p : ℝ) (n : ℕ), ∃ (C : ℝ), (0 : ℝ) ≤ C ∧ ∀ j ≤ n, ∀ (s : ℝ), ‖iteratedDeriv j (OAI.PlanarFalconer.radialStationaryProfile Ψ p) s‖ ≤ C
  t115 : ∀ {Ψ : ℝ → ℝ}, (∀ (t : ℝ), Ψ t ≠ (0 : ℝ) → t ∈ Set.Ioo (1 / 4 : ℝ) (4 : ℝ)) → ∀ (p : ℝ), tsupport (OAI.PlanarFalconer.radialStationaryProfile Ψ p) ⊆ Set.Icc (1 / 4 : ℝ) (4 : ℝ)
  t116 : ∀ (w : ℝ) (j : ℤ) {x y : ℝ}, x ∈ OAI.PlanarFalconer.realBin w j → y ∈ OAI.PlanarFalconer.realBin w j → |x - y| ≤ w
  t117 : ∀ (w : ℝ) (j : ℤ), MeasurableSet (OAI.PlanarFalconer.realBin w j)
  t118 : ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] {w : ℝ}, (0 : ℝ) < w → ∑' (j : ℤ), (μ : Set ℝ → ENNReal) (OAI.PlanarFalconer.realBin w j) ^ (2 : ℕ) ≤ (μ.prod μ : Set (ℝ × ℝ) → ENNReal) {z : ℝ × ℝ | |z.1 - z.2| ≤ w}
  t119 : ∀ (μ ν : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν] {w : ℝ}, (0 : ℝ) < w → ∫⁻ (z : ℝ × ℝ), ENNReal.ofReal ((1 : ℝ) / ((1 : ℝ) + |z.1 - z.2| / w) ^ (2 : ℕ)) ∂μ.prod ν ≤ OAI.PlanarFalconer.binKernelConstant * (OAI.PlanarFalconer.binL2Norm μ w * OAI.PlanarFalconer.binL2Norm ν w)
  t120 : ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] {w : ℝ}, (0 : ℝ) < w → ∫⁻ (z : ℝ × ℝ), ENNReal.ofReal ((1 : ℝ) / ((1 : ℝ) + |z.1 - z.2| / w) ^ (2 : ℕ)) ∂μ.prod μ ≤ OAI.PlanarFalconer.binKernelConstant * (μ.prod μ : Set (ℝ × ℝ) → ENNReal) {z : ℝ × ℝ | |z.1 - z.2| ≤ w}
  t121 : ∀ (μ ν : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν] {w : ℝ}, (0 : ℝ) < w → ∀ (C s₀ : ℝ), (μ.prod ν : Set (ℝ × ℝ) → ENNReal) {z : ℝ × ℝ | |z.1 - z.2 - s₀| ≤ C * w} ≤ (↑(OAI.PlanarFalconer.bandOffsets C).card : ENNReal) * (OAI.PlanarFalconer.binL2Norm μ w * OAI.PlanarFalconer.binL2Norm ν w)
  t122 : ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] {w : ℝ}, (0 : ℝ) < w → ∀ (C s₀ : ℝ), (μ.prod μ : Set (ℝ × ℝ) → ENNReal) {z : ℝ × ℝ | |z.1 - z.2 - s₀| ≤ C * w} ≤ (↑(OAI.PlanarFalconer.bandOffsets C).card : ENNReal) * (μ.prod μ : Set (ℝ × ℝ) → ENNReal) {z : ℝ × ℝ | |z.1 - z.2| ≤ w}
  t123 : ∀ (A : ℕ → ℝ) (N q a₀ t₀ : ℕ) {a p : ℕ}, a ≤ p → {d ∈ OAI.PlanarFalconer.remainingPolicyDescriptors A N q a₀ t₀ a | p < OAI.PlanarFalconer.descriptorAnchor d} = OAI.PlanarFalconer.remainingPolicyDescriptors A N q a₀ t₀ p
  t124 : ∀ (f : SchwartzMap ℝ ℂ) (τ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure τ] (φ : SchwartzMap ℝ ℂ), ∫ (x : ℝ), (φ : ℝ → ℂ) x * OAI.PlanarFalconer.kernelMeasureConvolution (OAI.PlanarFalconer.sourceInverseKernel (⇑f : ℝ → ℂ)) τ x = ((2 : ℝ) * Real.pi)⁻¹ • ∫ (r : ℝ), (f : ℝ → ℂ) r * (MeasureTheory.charFun τ r * (FourierTransform.fourier φ : ℝ → ℂ) (r / ((2 : ℝ) * Real.pi)))
  t125 : ∀ (p : ENNReal) [inst : Fact ((1 : ENNReal) ≤ p)] (φ : SchwartzMap ℝ ℂ) (f : ↥(MeasureTheory.Lp ℂ p MeasureTheory.MeasureSpace.volume)), (OAI.PlanarFalconer.schwartzLpTest p φ : ↥(MeasureTheory.Lp ℂ p MeasureTheory.MeasureSpace.volume) → ℂ) f = ∫ (x : ℝ), (φ : ℝ → ℂ) x * (↑(↑f : ℝ →ₘ[MeasureTheory.MeasureSpace.volume] ℂ) : ℝ → ℂ) x
  t126 : ∀ (τ : MeasureTheory.FiniteMeasure ℝ) (τN : ℕ → MeasureTheory.FiniteMeasure ℝ) (φ : SchwartzMap ℝ ℂ) (n : ℕ), (OAI.PlanarFalconer.schwartzLpTest (1 : ENNReal) φ : ↥(MeasureTheory.Lp ℂ (1 : ENNReal) MeasureTheory.MeasureSpace.volume) → ℂ) (OAI.PlanarFalconer.shellL1Error τ τN n) + (OAI.PlanarFalconer.schwartzLpTest (2 : ENNReal) φ : ↥(MeasureTheory.Lp ℂ (2 : ENNReal) MeasureTheory.MeasureSpace.volume) → ℂ) (OAI.PlanarFalconer.shellL2Term τN n) = ∫ (x : ℝ), (φ : ℝ → ℂ) x * OAI.PlanarFalconer.kernelMeasureConvolution (OAI.PlanarFalconer.sourceShellKernel n) (↑τ : MeasureTheory.Measure ℝ) x
  t127 : ∀ (p : ENNReal) [inst : Fact ((1 : ENNReal) ≤ p)] (φ : SchwartzMap ℝ ℂ) (f : ℕ → ↥(MeasureTheory.Lp ℂ p MeasureTheory.MeasureSpace.volume)), Summable f → Filter.Tendsto (fun (N : ℕ) => ∑ n ∈ Finset.range N, (OAI.PlanarFalconer.schwartzLpTest p φ : ↥(MeasureTheory.Lp ℂ p MeasureTheory.MeasureSpace.volume) → ℂ) (f n)) Filter.atTop (nhds ((OAI.PlanarFalconer.schwartzLpTest p φ : ↥(MeasureTheory.Lp ℂ p MeasureTheory.MeasureSpace.volume) → ℂ) (∑' (n : ℕ), f n)))
  t128 : ∀ (p : ENNReal) [inst : Fact ((1 : ENNReal) ≤ p)] (φ : SchwartzMap ℝ ℂ) (f : ℝ → ℂ) (hf : MeasureTheory.MemLp f p MeasureTheory.MeasureSpace.volume), (OAI.PlanarFalconer.schwartzLpTest p φ : ↥(MeasureTheory.Lp ℂ p MeasureTheory.MeasureSpace.volume) → ℂ) (MeasureTheory.MemLp.toLp f hf) = ∫ (x : ℝ), (φ : ℝ → ℂ) x * f x
  t129 : ∀ (f φ : SchwartzMap ℝ ℂ) (τ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure τ], MeasureTheory.Integrable (fun (r : ℝ) => (f : ℝ → ℂ) r * (MeasureTheory.charFun τ r * (FourierTransform.fourier φ : ℝ → ℂ) (r / ((2 : ℝ) * Real.pi)))) MeasureTheory.MeasureSpace.volume
  t130 : ∀ (τ : MeasureTheory.FiniteMeasure ℝ) (τN : ℕ → MeasureTheory.FiniteMeasure ℝ) (n : ℕ), ‖OAI.PlanarFalconer.shellL1Error τ τN n‖ ≤ (OAI.PlanarFalconer.variationDistance τ (τN (n + (1 : ℕ)))).toReal * ∫ (x : ℝ), ‖OAI.PlanarFalconer.sourceShellKernel (0 : ℕ) x‖
  t131 : ∀ (τN : ℕ → MeasureTheory.FiniteMeasure ℝ) {γ C : ℝ}, (0 : ℝ) < γ → (0 : ℝ) < C → ∀ (N₀ : ℕ), (∀ N ≥ N₀, OAI.PlanarFalconer.shellEnergy (↑(τN N) : MeasureTheory.Measure ℝ) N ≤ C * (2 : ℝ) ^ (-γ * (↑N : ℝ))) → Summable fun (n : ℕ) => ‖OAI.PlanarFalconer.shellL2Term τN n‖
  t132 : ∀ (r : ℝ), (OAI.PlanarFalconer.sourceLowpassSchwartz : ℝ → ℂ) r = (↑(OAI.PlanarFalconer.sourceShellLowpass (0 : ℕ) r) : ℂ)
  t133 : ∀ (τ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure τ] (f : ℝ → ℂ), MeasureTheory.Integrable f MeasureTheory.MeasureSpace.volume → Filter.Tendsto (fun (n : ℕ) => ∫ (r : ℝ), OAI.PlanarFalconer.sourceShellLowpass n r • (MeasureTheory.charFun τ r * f r)) Filter.atTop (nhds (∫ (r : ℝ), MeasureTheory.charFun τ r * f r))
  t134 : ∀ {A : ℕ → ℝ} {N n : ℕ} {sig kap : ℝ}, (0 : ℕ) < N → (0 : ℝ) < sig → (0 : ℝ) < kap → kap ≤ (1 : ℝ) → ⌈(10 : ℝ) * sig * (↑N : ℝ)⌉₊ < OAI.PlanarFalconer.sourcePolicyBlock N kap → ∀ (b : OAI.PlanarFalconer.PolicyBranch A N (OAI.PlanarFalconer.sourcePolicyBlock N kap) sig n), (↑(OAI.PlanarFalconer.branchNonlowCount b.label n) : ℝ) ≤ (20 : ℝ) / kap ∧ (↑(OAI.PlanarFalconer.branchCount b.label n OAI.PlanarFalconer.BranchLabel.low) : ℝ) ≤ (1 : ℝ) / sig ∧ (↑n : ℝ) ≤ (20 : ℝ) / kap + (1 : ℝ) / sig
  t135 : ∀ (τ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure τ] (φ : SchwartzMap ℝ ℂ), ((2 : ℝ) * Real.pi)⁻¹ • ∫ (r : ℝ), MeasureTheory.charFun τ r * (FourierTransform.fourier φ : ℝ → ℂ) (r / ((2 : ℝ) * Real.pi)) = ∫ (y : ℝ), (φ : ℝ → ℂ) y ∂τ
  t136 : ∀ {sig kap : ℝ}, (0 : ℝ) < sig → (0 : ℝ) < kap → (1 : ℝ) + (20 : ℝ) / kap + (1 : ℝ) / sig < (↑(OAI.PlanarFalconer.sourceSmoothingLevels sig kap) : ℝ)
  t137 : ∀ {a : ℝ}, (0 : ℝ) < a → Summable fun (n : ℕ) => (2 : ℝ) ^ (-a * (↑n : ℝ))
  t138 : ∀ {sig kap : ℝ}, (0 : ℝ) < sig → (0 : ℝ) < kap → sig < kap / (1000 : ℝ) → ∃ (N₀ : ℕ), (0 : ℕ) < N₀ ∧ ∀ N ≥ N₀, ∀ (A : ℕ → ℝ) (s u : OAI.PlanarFalconer.BranchState) (label : OAI.PlanarFalconer.BranchLabel), OAI.PlanarFalconer.BranchState.Valid N sig s → OAI.PlanarFalconer.BranchStep A N (OAI.PlanarFalconer.sourcePolicyBlock N kap) sig s label u → OAI.PlanarFalconer.BranchState.Valid N sig u ∧ s.start ≤ u.start ∧ u.finish ≤ s.finish
  t139 : ∀ {sig kap : ℝ}, (0 : ℝ) < sig → (0 : ℝ) < kap → kap ≤ (1 : ℝ) → sig < kap / (1000 : ℝ) → ∃ (N₀ : ℕ), (0 : ℕ) < N₀ ∧ ∀ N ≥ N₀, ∀ (A : ℕ → ℝ) (n : ℕ) (b : OAI.PlanarFalconer.PolicyBranch A N (OAI.PlanarFalconer.sourcePolicyBlock N kap) sig n), (b.state (0 : ℕ)).index = (0 : ℕ) → (↑(OAI.PlanarFalconer.branchNonlowCount b.label n) : ℝ) ≤ (20 : ℝ) / kap ∧ (↑(OAI.PlanarFalconer.branchCount b.label n OAI.PlanarFalconer.BranchLabel.low) : ℝ) ≤ (1 : ℝ) / sig ∧ (↑n : ℝ) ≤ (20 : ℝ) / kap + (1 : ℝ) / sig ∧ ∀ j ≤ n, (↑(b.state j).index : ℝ) + (1 : ℝ) ≤ (1 : ℝ) + (20 : ℝ) / kap + (1 : ℝ) / sig ∧ (b.state j).index + (1 : ℕ) < OAI.PlanarFalconer.sourceSmoothingLevels sig kap
  t140 : ∀ {sig kap : ℝ}, (0 : ℝ) < sig → sig < kap / (1000 : ℝ) → ∃ (N₀ : ℕ), (0 : ℕ) < N₀ ∧ ∀ N ≥ N₀, ⌈(10 : ℝ) * sig * (↑N : ℝ)⌉₊ < OAI.PlanarFalconer.sourcePolicyBlock N kap ∧ (10 : ℝ) * sig * (↑N : ℝ) ≤ (↑(OAI.PlanarFalconer.sourcePolicyBlock N kap) : ℝ) ∧ sig * (↑N : ℝ) ≤ (↑(OAI.PlanarFalconer.sourcePolicyBlock N kap) : ℝ)
  t141 : ∀ (A : ℕ → ℝ) (N q D : ℕ) (sig lam eps C terminal floor error L E : ℝ) (root : OAI.PlanarFalconer.BranchState) (energies : OAI.PlanarFalconer.BranchState → ℝ → Prop), (0 : ℕ) < N → (0 : ℕ) < q → (0 : ℝ) < sig → (1 : ℝ) ≤ C → (0 : ℝ) ≤ L → (0 : ℝ) ≤ E → (∀ (s u : OAI.PlanarFalconer.BranchState) (l : OAI.PlanarFalconer.BranchLabel), OAI.PlanarFalconer.BranchState.Valid N sig s → OAI.PlanarFalconer.BranchStep A N q sig s l u → OAI.PlanarFalconer.BranchState.Valid N sig u) → (∀ (n : ℕ) (b : OAI.PlanarFalconer.PolicyBranch A N q sig n), b.state (0 : ℕ) = root → n ≤ D) → (∀ (s : OAI.PlanarFalconer.BranchState), OAI.PlanarFalconer.BranchState.Valid N sig s → s.finish ≤ s.start + (100 : ℕ) * q → ∀ (x : ℝ), energies s x → x ≤ terminal) → (∀ (s : OAI.PlanarFalconer.BranchState), OAI.PlanarFalconer.BranchState.Valid N sig s → (∃ (n : ℕ) (b : OAI.PlanarFalconer.PolicyBranch A N q sig n), b.state (0 : ℕ) = root ∧ b.state n = s) → s.start + (100 : ℕ) * q < s.finish → ∀ (M : ℝ), (0 : ℝ) ≤ M → floor ≤ M → (∀ (u : OAI.PlanarFalconer.BranchState) (l : OAI.PlanarFalconer.BranchLabel), OAI.PlanarFalconer.BranchStep A N q sig s l u → ∀ (x : ℝ), energies u x → ((2 : ℝ) ^ N) ^ OAI.PlanarFalconer.branchExponent A lam sig eps s l u * x ≤ M) → ∀ (x : ℝ), energies s x → x ≤ C * M + error) → (∀ (n : ℕ) (b : OAI.PlanarFalconer.PolicyBranch A N q sig n), b.state (0 : ℕ) = root → b.weight lam eps * terminal ≤ L) → (∀ (n : ℕ) (b : OAI.PlanarFalconer.PolicyBranch A N q sig n), b.state (0 : ℕ) = root → b.weight lam eps * floor ≤ L) → (∀ (n : ℕ) (b : OAI.PlanarFalconer.PolicyBranch A N q sig n), b.state (0 : ℕ) = root → b.weight lam eps * error ≤ E) → ∀ (n : ℕ) (b : OAI.PlanarFalconer.PolicyBranch A N q sig n), b.state (0 : ℕ) = root → ∀ (x : ℝ), energies (b.state n) x → b.weight lam eps * x ≤ (C + (1 : ℝ)) ^ (D - n + (1 : ℕ)) * (L + E)
end

section
namespace OMA.R_wp_falconer_s_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1
def H1 : Prop := ∀ [_c0 : FalcCut0] [_c1 : FalcCut1] [_c2 : FalcCut2], FalcCut3
def H2 : Prop := ∀ [_c0 : FalcCut0] [_c1 : FalcCut1] [_c2 : FalcCut2], FalcCut3 → ∀ d : ℕ, 2 ≤ d → ∀ μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)), MeasureTheory.IsProbabilityMeasure μ → IsCompact μ.support → ∀ s C : ℝ, (d : ℝ) / 2 < s → 0 < C → (∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, 0 < t → μ (Metric.ball x t) ≤ ENNReal.ofReal (C * t ^ s)) → 0 < MeasureTheory.volume {r : ℝ | ∃ x ∈ μ.support, ∃ y ∈ μ.support, dist x y = r}
theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R2_H2_R2_H2_R1_H2_R1.H2 :=
  fun h1 h2 _c0 _c1 _c2 => @h2 _c0 _c1 _c2 (@h1 _c0 _c1 _c2)
end OMA.R_wp_falconer_s_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1
end
