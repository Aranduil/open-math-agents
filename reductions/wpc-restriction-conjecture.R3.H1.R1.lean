import OMAReductions.R_wpc_restriction_conjecture_R3
/-
改编自 OpenAI 的 Local smoothing for the Euclidean wave equation
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI
及 @laurilehtinen 的 Lean 4.33.1 移植 https://github.com/lefttosolve2/open-math-agents/pull/383245
Apache-2.0。按内核依赖重组，改写方程与估计之间的接口。
-/
open MeasureTheory Set Module
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexOrder MatrixOrder Topology ENNReal
noncomputable section
namespace OMA.R_wpc_restriction_conjecture_R3_H1_R1

theorem characterizeSet {X : Type*} (f : X → Prop) :
    ∃! S : Set X, ∀ x, x ∈ S ↔ f x :=
  ⟨{x | f x}, fun _ => Iff.rfl, fun _ h => Set.ext h⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem packetPotentials (n : ℕ) {ι : Type} [Fintype ι]
    (R : EuclideanSpace ℝ (Option (Fin (n+1))) ≃L[ℝ] EuclideanSpace ℝ (Option (Fin (n+1))))
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin (n+1) → ℝ) (lam : ℝ) :
    ∃! S : Set (EuclideanSpace ℝ (Fin (n+3) × Fin 3) → ℝ),
      let mkQ (r i j k : ℝ) : _root_.Quaternion ℝ := ⟨r, i, j, k⟩
      let Q := Quaternion ℝ
      let hessianMap {m s : Type} [Fintype s] (e : s → Q)
          (H : Matrix (m × s) (m × s) ℝ) : Matrix m m Q :=
        fun a b => ∑ α, ∑ β, H (a, α) (b, β) • (e α * star (e β))
      let outer {m : Type} (g : m → Q) : Matrix m m Q :=
        fun a b => g a * star (g b)
      let threeSlots : Fin 3 → Q := ![1, mkQ 0 1 0 0, mkQ 0 0 1 0]
      let Index (d : ℕ) := Option (Option (Fin d))
      let tangentVector {d : ℕ} (v W : Fin d → ℂ) : Index d → ℂ :=
        fun
        | none => 1
        | some none => -(∑ i, W i * v i) / 2
        | some (some i) => (v i + W i) / 2
      let complexK (z : ℂ) : Quaternion ℝ := mkQ z.re 0 0 z.im
      let qi : Quaternion ℝ := mkQ 0 1 0 0
      let currentColumn {d : ℕ} {ι : Type} [Fintype ι]
          (W : Fin d → ℂ) (v : ι → Fin d → ℂ)
          (amplitude : ι → Quaternion ℝ) : Index d → Quaternion ℝ :=
        fun a => ∑ j, complexK (tangentVector (v j) W a) * star (amplitude j)
      let currentMatrix {d : ℕ} {ι : Type} [Fintype ι]
          (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (amplitude : ι → Quaternion ℝ) :=
        outer (currentColumn W v amplitude)
      let phi {d : ℕ} (z : Index d → ℂ) : ℂ :=
        z (some none) + (∑ i, z (some (some i)) * z (some (some i))) / (2 * z none)
      let ratio {d : ℕ} (z : Index d → ℂ) : Fin d → ℂ :=
        fun i => z (some (some i)) / z none
      let squaredDistance {d : ℕ} (W : Fin d → ℂ) (v : Fin d → ℝ) : ℝ :=
        ∑ i, ‖W i - (v i : ℂ)‖ ^ 2
      let movingUnit {d : ℕ} (z : Index d → ℂ) : ℂ := z none / (‖z none‖ : ℂ)
      let realPhaseRow {d : ℕ} (v : Fin d → ℝ) : Index d → ℝ :=
        fun
        | none => -(∑ i, v i * v i) / 2
        | some none => 1
        | some (some i) => v i
      let phaseArgument {d : ℕ} (L x : Index d → ℝ) : ℝ := ∑ a, L a * x a
      let phaseF {d : ℕ} (cR cI : ℝ) (L x : Index d → ℝ) : ℝ :=
        cR * Real.cos (phaseArgument L x) - cI * Real.sin (phaseArgument L x)
      let phaseG {d : ℕ} (cR cI : ℝ) (L x : Index d → ℝ) : ℝ :=
        cR * Real.sin (phaseArgument L x) + cI * Real.cos (phaseArgument L x)
      let movingEmbed (e c : ℂ) : Quaternion ℝ :=
        (c.re : Quaternion ℝ) + (complexK e * qi) * (c.im : Quaternion ℝ)
      let modeCovector {d : ℕ} (κ : ℝ) (v : Fin d → ℝ) (a : Index d) : ℝ :=
        κ * realPhaseRow v a
      let phaseComplex {d : ℕ} (cR cI : ℝ) (L x : Index d → ℝ) : ℂ :=
        ⟨phaseF cR cI L x, phaseG cR cI L x⟩
      let modeEnvelope {d : ℕ} (κ : ℝ) (v : Fin d → ℝ) (z : Index d → ℂ) : ℝ :=
        Real.exp (-(d : ℝ) / 2 * Real.log ‖z none‖ -
          κ * ‖z none‖ / 2 * squaredDistance (ratio z) v)
      let modeAmplitude {d : ℕ} (κ cR cI : ℝ) (v : Fin d → ℝ)
          (x : Index d → ℝ) (z : Index d → ℂ) : Quaternion ℝ :=
        movingEmbed (movingUnit z)
          ((modeEnvelope κ v z : ℂ) * phaseComplex cR cI (modeCovector κ v) x)
      let frequencyNormalization (d : ℕ) (κ : ℝ) : ℝ := κ ^ ((d : ℝ) / 2)
      let normalizedModeAmplitude {d : ℕ} (κ cR cI : ℝ) (v : Fin d → ℝ)
          (x : Index d → ℝ) (z : Index d → ℂ) : Quaternion ℝ :=
        modeAmplitude κ (frequencyNormalization d κ * cR) (frequencyNormalization d κ * cI) v x z
      let waveCurrent {d : ℕ} {ι : Type} [Fintype ι] (κ cR cI : ι → ℝ)
          (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) :
          Matrix (Index d) (Index d) (Quaternion ℝ) :=
        currentMatrix (ratio z) (fun j i => (v j i : ℂ))
          (fun j => normalizedModeAmplitude (κ j) (cR j) (cI j) (v j) x z)
      let CurrentSpace (d : ℕ) := (Index d → ℝ) × (Index d → ℂ)
      let fiberMap {d : ℕ} (w a : ℝ) (z : Index d → ℂ) : Option (Fin d) → ℂ :=
        fun
        | none => 10 * phi z / (a : ℂ)
        | some i => ratio z i / (w : ℂ)
      let fiberDefining {d : ℕ} (w a : ℝ) (z : Index d → ℂ) : ℝ :=
        (∑ i, ‖fiberMap w a z i‖ ^ 2) - 1
      let imaginarySlot : Fin 3 → ℂ := ![0, 1, Complex.I]
      let imaginaryDirection {ι : Type} [DecidableEq ι] (a : ι) (α : Fin 3) : ι → ℂ :=
        imaginarySlot α • Pi.single a 1
      let imaginaryHessian {ι : Type} [Fintype ι] [DecidableEq ι]
          (u : (ι → ℂ) → ℝ) (z : ι → ℂ) : Matrix ι ι Q :=
        hessianMap threeSlots (fun p q =>
          (fderiv ℝ (fderiv ℝ u) z (imaginaryDirection p.1 p.2)) (imaginaryDirection q.1 q.2))
      let fiberHessian {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
          Matrix (Index d) (Index d) (Quaternion ℝ) :=
        imaginaryHessian (fiberDefining w a) z
      let cutoffCurrent {d : ℕ} (g : ℂ → ℝ) (a : ℝ)
          (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) Q)
          (x : Index d → ℝ) (z : Index d → ℂ) : Matrix (Index d) (Index d) Q :=
        g (phi z / (a : ℂ)) • A x z
      let phaseBump : ContDiffBump (0 : ℂ) := {
        rIn := 1 / 100
        rOut := 1 / 20
        rIn_pos := by norm_num
        rIn_lt_rOut := by norm_num }
      let phaseCutoff : ℂ → ℝ := phaseBump
      let CoordinateSpace (m s : ℕ) := EuclideanSpace ℝ (Fin m × Fin s)
      let coordinateVector {m s : ℕ} (i : Fin m × Fin s) : CoordinateSpace m s :=
        EuclideanSpace.single i 1
      let realHessian {m s : ℕ} (f : CoordinateSpace m s → ℝ) (x : CoordinateSpace m s) :
          Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ :=
        fun i j ↦ (fderiv ℝ (fderiv ℝ f) x (coordinateVector i)) (coordinateVector j)
      let quaternionHessian {m s : ℕ} (e : Fin s → Quaternion ℝ)
          (f : CoordinateSpace m s → ℝ) (x : CoordinateSpace m s) :
          Matrix (Fin m) (Fin m) (Quaternion ℝ) :=
        hessianMap e (realHessian f x)
      let quaternionMatrix (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
        !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]
      let complexify {m n : Type} (A : Matrix m n (Quaternion ℝ)) :
          Matrix (m × Fin 2) (n × Fin 2) ℂ :=
        fun i j => quaternionMatrix (A i.1 j.1) i.2 j.2
      let symplecticUnit : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
      let skewQuaternion (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
        quaternionMatrix q * symplecticUnit
      let skewComplexify {n : Type} (A : Matrix n n (Quaternion ℝ)) :
          Matrix (n × Fin 2) (n × Fin 2) ℂ :=
        fun i j => skewQuaternion (A i.1 j.1) i.2 j.2
      let pfaffian (n : ℕ)
          (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) : ℂ :=
        (2 ^ n * (n.factorial : ℂ))⁻¹ *
          ∑ σ : Equiv.Perm (Fin n × Fin 2),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M (σ (i, 0)) (σ (i, 1))
      let mooreDet (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : ℝ :=
        (pfaffian n (skewComplexify A)).re
      let pfaffianDifferential (n : ℕ)
          (M N : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) : ℂ :=
        (2 ^ n * (n.factorial : ℂ))⁻¹ *
          ∑ σ : Equiv.Perm (Fin n × Fin 2), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, M (σ (j, 0)) (σ (j, 1))) *
              N (σ (i, 0)) (σ (i, 1))
      let mooreDifferential (n : ℕ)
          (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : ℝ :=
        (pfaffianDifferential n (skewComplexify A) (skewComplexify D)).re
      let rawCofactor (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
          Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
        fun i j => star (mkQ (mooreDifferential n A (Matrix.single j i 1))
          (mooreDifferential n A (Matrix.single j i (mkQ 0 1 0 0)))
          (mooreDifferential n A (Matrix.single j i (mkQ 0 0 1 0)))
          (mooreDifferential n A (Matrix.single j i (mkQ 0 0 0 1))))
      let mooreCofactor (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
          Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
        (1 / 2 : ℝ) • (rawCofactor n A + (rawCofactor n A)ᴴ)
      let matrixToFin {ι : Type} [Fintype ι] (A : Matrix ι ι Q) : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) Q :=
        fun i j => A ((Fintype.equivFin ι).symm i) ((Fintype.equivFin ι).symm j)
      let matrixFromFin {ι : Type} [Fintype ι] (A : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) Q) : Matrix ι ι Q :=
        fun i j => A (Fintype.equivFin ι i) (Fintype.equivFin ι j)
      let indexedCofactor {ι : Type} [Fintype ι] (A : Matrix ι ι Q) : Matrix ι ι Q :=
        matrixFromFin (mooreCofactor (Fintype.card ι) (matrixToFin A))
      let fiberCofactor {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
          Matrix (Index d) (Index d) (Quaternion ℝ) := indexedCofactor (fiberHessian w a z)
      let averagedWaveCurrent {d : ℕ} {ι α : Type} [Fintype ι] [MeasurableSpace α] (μ : Measure α) (shift : α → Index d → ℝ)
          (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
          (x : Index d → ℝ) (z : Index d → ℂ) : Matrix (Index d) (Index d) (Quaternion ℝ) :=
        ∫ t, waveCurrent κ cR cI v (x + shift t) z ∂μ
      let regularizedCurrent {d : ℕ} {ι α : Type} [Fintype ι] [MeasurableSpace α] (μ : Measure α) (shift : α → Index d → ℝ) (h a : ℝ)
          (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
          (x : Index d → ℝ) (z : Index d → ℂ) : Matrix (Index d) (Index d) (Quaternion ℝ) :=
        cutoffCurrent phaseCutoff a (averagedWaveCurrent μ shift κ cR cI v) x z +
          h ^ (50 * (d + 1)) • fiberCofactor (1 / 10) a z
      let SpatialSpace (d : ℕ) := EuclideanSpace ℝ (Option (Fin d))
      let kernelProfile (d : ℕ) (x : SpatialSpace d) : ℝ :=
        (1 + ‖x‖ ^ 2) ^ (-(2 * ((d : ℝ) + 1) + 4) / 2)
      let kernelConstant (d : ℕ) : ℝ := (∫ x, kernelProfile d x)⁻¹
      let smoothingKernel (d : ℕ) (h : ℝ) (x : SpatialSpace d) : ℝ :=
        kernelConstant d * (h ^ (d + 1))⁻¹ * kernelProfile d (h⁻¹ • x)
      let sourceKernelMeasure (d : ℕ) (h : ℝ) : Measure (SpatialSpace d) :=
        volume.withDensity (fun x => ENNReal.ofReal (smoothingKernel d h x))
      let SpatialCube (d : ℕ) := Option (Fin d) → Set.Icc (0 : ℝ) 100
      let wrapSpatial (d : ℕ) (x : SpatialSpace d) : SpatialCube d := fun i =>
        ⟨100 * Int.fract (x i / 100), by
          constructor
          · positivity
          · have hi := Int.fract_lt_one (x i / 100)
            linarith⟩
      let nullSpatialShift {d : ℕ} (x : SpatialSpace d) : Index d → ℝ :=
        fun
        | none => -x none / Real.sqrt 2
        | some none => -x none / Real.sqrt 2
        | some (some i) => -x (some i)
      let spatialCubeVector {d : ℕ} (t : SpatialCube d) : SpatialSpace d :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).symm (fun i => (t i : ℝ))
      let latticeKernelMeasure {d : ℕ} (R : SpatialSpace d ≃L[ℝ] SpatialSpace d)
          (h : ℝ) : Measure (SpatialCube d) :=
        (sourceKernelMeasure d h).map (fun x => wrapSpatial d (R.symm x))
      let latticeCubeShift {d : ℕ} (R : SpatialSpace d ≃L[ℝ] SpatialSpace d)
          (t : SpatialCube d) : Index d → ℝ :=
        nullSpatialShift (R (spatialCubeVector t))
      let latticeRegularizedCurrent {d : ℕ} {ι : Type} [Fintype ι] (R : SpatialSpace d ≃L[ℝ] SpatialSpace d)
          (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
          (x : Index d → ℝ) (z : Index d → ℂ) : Matrix (Index d) (Index d) (Quaternion ℝ) :=
        regularizedCurrent (latticeKernelMeasure R h) (latticeCubeShift R) h a κ cR cI v x z
      let realMatrixAction {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
          EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B
      let realLift {ι κ : Type} (H : Matrix ι κ ℝ) : Matrix ι κ Q :=
        H.map (algebraMap ℝ Q)
      let slotLift {n s : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
          Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ :=
        fun p q => if p.2 = q.2 then R p.1 q.1 else 0
      let rotatedCurrent {n s : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
          (A : CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
          CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
        fun x => (realLift R)ᴴ * A (realMatrixAction (slotLift R) x) * realLift R
      let nullRotation (d : ℕ) : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
        Fin.cases
          (Fin.cases (Real.sqrt 2)⁻¹ (Fin.cases (Real.sqrt 2)⁻¹ (fun _ => 0)))
          (Fin.cases
            (Fin.cases (-(Real.sqrt 2)⁻¹) (Fin.cases (Real.sqrt 2)⁻¹ (fun _ => 0)))
            (fun i => Fin.cases 0 (Fin.cases 0 (fun j => if i = j then 1 else 0))))
      let nullIndexEquiv (d : ℕ) : Fin (d + 2) ≃ Index d :=
        (finSuccEquiv (d + 1)).trans (Equiv.optionCongr (finSuccEquiv d))
      let nullCoordinateProjection (d : ℕ) : CoordinateSpace (d + 2) 3 →L[ℝ] CurrentSpace d :=
        (ContinuousLinearMap.pi fun i => EuclideanSpace.proj ((nullIndexEquiv d).symm i, 0)).prod
          (ContinuousLinearMap.pi fun i =>
            Complex.ofRealCLM.comp (EuclideanSpace.proj ((nullIndexEquiv d).symm i, 1)) +
              Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj ((nullIndexEquiv d).symm i, 2)))
      let nullMatrixReindex (d : ℕ) : (Index d → Index d → Quaternion ℝ) →L[ℝ]
          (Fin (d + 2) → Fin (d + 2) → Quaternion ℝ) :=
        ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
          (ContinuousLinearMap.proj (nullIndexEquiv d j) : (Index d → Quaternion ℝ) →L[ℝ] Quaternion ℝ).comp
            (ContinuousLinearMap.proj (nullIndexEquiv d i) :
              (Index d → Index d → Quaternion ℝ) →L[ℝ] (Index d → Quaternion ℝ))
      let nullIndexedCurrent {d : ℕ} (A : CurrentSpace d → Index d → Index d → Quaternion ℝ) :
          CoordinateSpace (d + 2) 3 → Fin (d + 2) → Fin (d + 2) → Quaternion ℝ :=
        nullMatrixReindex d ∘ A ∘ nullCoordinateProjection d
      let physicalToNullCurrentPoint (d : ℕ) (x : CoordinateSpace (d + 2) 3) : CurrentSpace d :=
        nullCoordinateProjection d (realMatrixAction (slotLift (nullRotation d)) x)
      let physicalLift (d : ℕ) : (Option (Fin d) → ℂ) →L[ℝ] (Index d → ℂ) :=
        ContinuousLinearMap.pi fun b => match b with
          | none => (Real.sqrt 2)⁻¹ • ContinuousLinearMap.proj none
          | some none => (Real.sqrt 2)⁻¹ • ContinuousLinearMap.proj none
          | some (some i) => ContinuousLinearMap.proj (some i)
      let physicalTimeOffset {d : ℕ} (τ : ℂ) : Index d → ℂ :=
        fun
        | none => (Real.sqrt 2)⁻¹ • τ
        | some none => -(Real.sqrt 2)⁻¹ • τ
        | some (some _) => 0
      let physicalEmbedding {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) : Index d → ℂ :=
        physicalLift d q + physicalTimeOffset τ
      let physicalFiberDefining {d : ℕ} (w a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ) : ℝ :=
        fiberDefining w a (physicalEmbedding τ q)
      let fullPhysicalProjection (d : ℕ) :
          CoordinateSpace (d + 2) 3 →L[ℝ] (ℂ × (Option (Fin d) → ℂ)) :=
        (Complex.ofRealCLM.comp (EuclideanSpace.proj ((0 : Fin (d + 2)), (1 : Fin 3))) +
          Complex.I • Complex.ofRealCLM.comp
            (EuclideanSpace.proj ((0 : Fin (d + 2)), (2 : Fin 3)))).prod
        (ContinuousLinearMap.pi fun i =>
          Complex.ofRealCLM.comp (EuclideanSpace.proj (((finSuccEquiv d).symm i).succ, (1 : Fin 3))) +
            Complex.I • Complex.ofRealCLM.comp
              (EuclideanSpace.proj (((finSuccEquiv d).symm i).succ, (2 : Fin 3))))
      let physicalBackground (d : ℕ) (x : CoordinateSpace (d + 2) 3) : ℝ :=
        ‖phi (physicalToNullCurrentPoint d x).2‖ ^ 2
      let physicalFullDefining (d : ℕ) (a : ℝ) (x : CoordinateSpace (d + 2) 3) : ℝ :=
        physicalFiberDefining (1 / 10) a (fullPhysicalProjection d x).1 (fullPhysicalProjection d x).2
      let physicalLatticeCurrent {d : ℕ} {ι : Type} [Fintype ι]
          (R : SpatialSpace d ≃L[ℝ] SpatialSpace d)
          (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
          CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ) :=
        rotatedCurrent (nullRotation d) (nullIndexedCurrent
          (fun q => latticeRegularizedCurrent R h a κ cR cI v q.1 q.2))
      let physicalSpatialTranslate {d : ℕ} (y : SpatialSpace d) : CoordinateSpace (d + 2) 3 :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d + 2) × Fin 3 => ℝ)).symm
          (fun p => if p.2 = 0 then Fin.cases 0 (fun j => -y (finSuccEquiv d j)) p.1 else 0)
      let physicalPropagationDomain (d : ℕ) (a : ℝ) : Set (CoordinateSpace (d + 2) 3) :=
        {x | (a < ‖(fullPhysicalProjection d x).1‖ ∧ ‖(fullPhysicalProjection d x).1‖ < 4) ∧
          physicalFullDefining d a x < 0}
      let PacketLocalSmooth (d : ℕ) (a : ℝ) (u : CoordinateSpace (d + 2) 3 → ℝ) : Prop :=
        ∃ U : Set (CoordinateSpace (d + 2) 3), IsOpen U ∧ ContDiffOn ℝ ∞ u U ∧
          ∀ x, (a < ‖(fullPhysicalProjection d x).1‖ ∧ ‖(fullPhysicalProjection d x).1‖ < 4) →
            physicalFullDefining d a x ≤ 0 → x ∈ U
      ∀ u, u ∈ S ↔
        PacketLocalSmooth (n+1) a u ∧
        (∀ (j : Fin (n+2)) x, u (x + -physicalSpatialTranslate
          ((100:ℝ) • R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1))) = u x) ∧
        (∀ x ∈ physicalPropagationDomain (n+1) a, u x ≤ 0) ∧
        (∀ x, (a < ‖(fullPhysicalProjection (n+1) x).1‖ ∧
          ‖(fullPhysicalProjection (n+1) x).1‖ < 4) → physicalFullDefining (n+1) a x = 0 → u x = 0) ∧
        (∀ x ∈ physicalPropagationDomain (n+1) a,
          (complexify ((quaternionHessian threeSlots
            (fun y => lam * physicalBackground (n+1) y + u y) x).submatrix Fin.succ Fin.succ)).PosDef) ∧
        ∀ x ∈ physicalPropagationDomain (n+1) a,
          mooreDet (n+2) ((quaternionHessian threeSlots
            (fun y => lam * physicalBackground (n+1) y + u y) x).submatrix Fin.succ Fin.succ) =
              lam * (physicalLatticeCurrent R h a κ cR cI v x 0 0).re :=
  characterizeSet _

def H1 : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι],
    let E := EuclideanSpace ℝ (Option (Fin (n+1)))
    ∀ (R : E ≃L[ℝ] E) (h a : ℝ), 0 < h → 0 < a → a ≤ 1/4 →
    ∀ (k b c : ι → ℝ) (v : ι → Fin (n+1) → ℝ),
    let ξ := fun i => (WithLp.toLp 2 (fun j => Option.casesOn j
      (k i*(1-(∑ l, v i l*v i l)/2)/Real.sqrt 2) (fun l => k i*v i l)) : E)
    (∀ i j, ∃ m : ℤ, inner ℝ (ξ i) (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) =
      (m:ℝ)*(2*Real.pi)/100) → ∀ t : ℝ, 0 < t →
    (packetPotentials n R h a k b c v t).exists.choose.Nonempty

def H2 : Prop :=
  (∀ (n : ℕ) (ι : Type) [Fintype ι],
    let E := EuclideanSpace ℝ (Option (Fin (n+1)))
    ∀ (R : E ≃L[ℝ] E) (h a : ℝ), 0 < h → 0 < a → a ≤ 1/4 →
    ∀ (k b c : ι → ℝ) (v : ι → Fin (n+1) → ℝ),
    let ξ := fun i => (WithLp.toLp 2 (fun j => Option.casesOn j
      (k i*(1-(∑ l, v i l*v i l)/2)/Real.sqrt 2) (fun l => k i*v i l)) : E)
    (∀ i j, ∃ m : ℤ, inner ℝ (ξ i) (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) =
      (m:ℝ)*(2*Real.pi)/100) → ∀ t : ℝ, 0 < t →
    (packetPotentials n R h a k b c v t).exists.choose.Nonempty) →
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
    ∀ n : ℕ,
      let d := n+2
      let E := EuclideanSpace ℝ (Fin d)
      let T := UnitAddTorus (Fin d)
      let ξ := fun k : Fin d → ℤ => (2*Real.pi/100) • (WithLp.toLp 2 (fun i => (k i : ℝ)) : E)
      let F := EuclideanSpace ℝ (Option (Fin (n+1)))
      let k := fun x : F => (x none + ‖x‖)/Real.sqrt 2
      let v := fun x : F => ‖(k x)⁻¹ • (WithLp.toLp 2 (fun i => (x (some i) : ℂ)) : EuclideanSpace ℂ (Fin (n+1)))‖
      let J := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSuccEquiv (n+1)).symm).symm
      let p := 2*((n+2:ℝ)/(n+1))
      ∀ K : Set F, IsCompact K → (∀ x ∈ K, 0 < k x) → (∀ x ∈ K, v x ≤ 1/40) →
      ∀ A : ℝ, 0 ≤ A → ∃ C D b : ℝ, 0 < C ∧ 1 ≤ D ∧ 0 < b ∧ b ≤ 1 ∧
      ∀ h : ℝ, 0 < h → h ≤ b → ∀ R : E ≃ₗᵢ[ℝ] E,
      ∀ (s : Finset (Fin d → ℤ)) (a : s → ℂ),
      (∀ i : s, J (R (h • ξ i.val)) ∈ K) →
      (∀ i : s, Real.sqrt (D*(1+Real.log h⁻¹))*v (J (R (h • ξ i.val))) ≤ A) →
      let B := C*(1+Real.log h⁻¹)^(p*(3*((n:ℝ)+5)/2))
      let P := ∑ i : s, a i • UnitAddTorus.mFourier i.val
      let W := fun (t : ℝ) (x : T) => ∑ i : s,
        Complex.exp (-Complex.I * (t*‖ξ i.val‖ : ℝ)) * a i * UnitAddTorus.mFourier i.val x
      (∫ t in (1:ℝ)..2, ∫ x, ‖W t x‖ ^ p) ≤
        B * ‖P‖ ^ (p-2) * (∫ x, ‖P x‖ ^ 2)

def H3 : Prop :=
  (letI:MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
    ∀ n:ℕ,
      let d := n+2
      let E := EuclideanSpace ℝ (Fin d)
      let T := UnitAddTorus (Fin d)
      let ξ := fun k:Fin d → ℤ => (2*Real.pi/100) • (WithLp.toLp 2 (fun i => (k i:ℝ)):E)
      let F := EuclideanSpace ℝ (Option (Fin (n+1)))
      let k := fun x:F => (x none+‖x‖)/Real.sqrt 2
      let v := fun x:F => ‖(k x)⁻¹ • (WithLp.toLp 2 (fun i => (x (some i):ℂ)):EuclideanSpace ℂ (Fin (n+1)))‖
      let J := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSuccEquiv (n+1)).symm).symm
      let p := 2*((n+2:ℝ)/(n+1))
      ∀ K:Set F, IsCompact K → (∀ x ∈ K, 0<k x) → (∀ x ∈ K, v x≤1/40) →
      ∀ A:ℝ, 0≤A → ∃ C D b:ℝ, 0<C ∧ 1≤D ∧ 0<b ∧ b≤1 ∧
      ∀ h:ℝ, 0<h → h≤b → ∀ R:E ≃ₗᵢ[ℝ] E,
      ∀ (s:Finset (Fin d → ℤ)) (a:s → ℂ),
      (∀ i:s, J (R (h • ξ i.val)) ∈ K) →
      (∀ i:s, Real.sqrt (D*(1+Real.log h⁻¹))*v (J (R (h • ξ i.val)))≤A) →
      let B := C*(1+Real.log h⁻¹)^(p*(3*((n:ℝ)+5)/2))
      let P := ∑ i:s, a i • UnitAddTorus.mFourier i.val
      let W := fun (t:ℝ) (x:T) => ∑ i:s,
        Complex.exp (-Complex.I*(t*‖ξ i.val‖:ℝ))*a i*UnitAddTorus.mFourier i.val x
      (∫ t in (1:ℝ)..2, ∫ x, ‖W t x‖^p) ≤
        B*‖P‖^(p-2)*(∫ x, ‖P x‖^2)) →
  ∀ n:ℕ, 2≤n → ∀ p ε:ℝ, 2≤p → (0<ε ∨ (p=2 ∧ ε=0)) →
      let E := EuclideanSpace ℝ (Fin n)
      let F := fun (f:E → ℂ) (ξ:E) =>
        ∫ x, Complex.exp (-Complex.I*(inner ℝ x ξ:ℂ))*f x
      let G := fun (g:E → ℂ) (x:E) => (((2*Real.pi)^n)⁻¹:ℝ) •
        ∫ ξ, Complex.exp (Complex.I*(inner ℝ x ξ:ℂ))*g ξ
      let s := max 0 (((n:ℝ)-1)/2-n/p)+ε
      let μ:Measure (E × ℝ) := volume.prod (volume.restrict (Set.Icc 1 2))
      ∃ C:ℝ, 0<C ∧ ∀ f:SchwartzMap E ℂ,
        let J := G (fun ξ => ((1+‖ξ‖^2)^(s/2):ℝ) • F f ξ)
        let U := fun z:E × ℝ => G (fun ξ =>
          Complex.exp (-Complex.I*(z.2*‖ξ‖:ℝ))*F f ξ) z.1
        MemLp J (.ofReal p) volume ∧ MemLp U (.ofReal p) μ ∧
          eLpNorm U (.ofReal p) μ≤ENNReal.ofReal C*eLpNorm J (.ofReal p) volume

theorem main : H1 → H2 → H3 → OMA.R_wpc_restriction_conjecture_R3.H1 :=
  fun a b c => c (b a)

end OMA.R_wpc_restriction_conjecture_R3_H1_R1
