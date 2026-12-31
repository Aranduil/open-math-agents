import OMAReductions.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1
/-
改编自 OpenAI 的 Local smoothing for the Euclidean wave equation
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI
及 @laurilehtinen 的 Lean 4.33.1 移植 https://github.com/lefttosolve2/open-math-agents/pull/383245
Apache-2.0。按内核依赖重组，改写方程与估计之间的接口。
-/
open MeasureTheory Set Module
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexOrder MatrixOrder Topology ENNReal
noncomputable section
namespace OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H3_R1

open OMA.R_wpc_restriction_conjecture_R3_H1_R1 OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
theorem paddedFamilies (n : ℕ) {ι : Type} [Fintype ι]
    (R : EuclideanSpace ℝ (Option (Fin (n+1))) ≃L[ℝ] EuclideanSpace ℝ (Option (Fin (n+1))))
    (h a : ℝ) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n+1) → ℝ) (lam : ℝ) :
    ∃! S : Set ((EuclideanSpace ℝ (Fin 1 × Fin 3) → EuclideanSpace ℝ (Fin (n+2) × Fin 4) → ℝ) × EuclideanSpace ℝ (Fin 1 × Fin 3) × EuclideanSpace ℝ (Fin (n+2) × Fin 4)),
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
      let quaternionMatrix (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
        !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]
      let symplecticUnit : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
      let skewQuaternion (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
        quaternionMatrix q * symplecticUnit
      let skewComplexify {n : Type} (A : Matrix n n (Quaternion ℝ)) :
          Matrix (n × Fin 2) (n × Fin 2) ℂ :=
        fun i j => skewQuaternion (A i.1 j.1) i.2 j.2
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
      let spatialInjectionLinear (n s : ℕ) : CoordinateSpace n s →ₗ[ℝ] CoordinateSpace (n + 1) s := {
        toFun x := WithLp.toLp 2 (fun p => Fin.cases 0 (fun i => x (i, p.2)) p.1)
        map_add' x y := by
          ext ⟨i, α⟩
          refine Fin.cases ?_ (fun i => ?_) i
          · exact (zero_add (0:ℝ)).symm
          · rfl
        map_smul' c x := by
          ext ⟨i, α⟩
          refine Fin.cases ?_ (fun i => ?_) i
          · exact (smul_zero c : c • (0:ℝ) = 0).symm
          · rfl }
      let spatialInjection (n s : ℕ) : CoordinateSpace n s →L[ℝ] CoordinateSpace (n + 1) s :=
        (spatialInjectionLinear n s).toContinuousLinearMap
      let timeInjection (n s : ℕ) (z : CoordinateSpace 1 s) : CoordinateSpace (n + 1) s :=
        WithLp.toLp 2 (fun p => Fin.cases (z (0, p.2)) (fun _ => 0) p.1)
      let fiberEmbedding (n s : ℕ) (z : CoordinateSpace 1 s) (y : CoordinateSpace n s) :
          CoordinateSpace (n + 1) s := timeInjection n s z + spatialInjection n s y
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
      let complexRealCoordinates (ι : Type) : (ι → ℂ) ≃ᵐ (ι × Fin 2 → ℝ) :=
        (MeasurableEquiv.piCongrRight (fun _ : ι => Complex.measurableEquivPi)).trans
          (MeasurableEquiv.curry ι (Fin 2) ℝ).symm
      let spatialRealComplexIndex (ι : Type) : (ι ⊕ (ι × Fin 2)) ≃ (ι × Fin 3) := {
        toFun := Sum.elim (fun i => (i, 0)) (fun p => (p.1, p.2.succ))
        invFun p := Fin.cases (Sum.inl p.1) (fun j => Sum.inr (p.1, j)) p.2
        left_inv p := by cases p <;> rfl
        right_inv p := by rcases p with ⟨i, j⟩; refine Fin.cases ?_ (fun j => ?_) j <;> rfl }
      let spatialRealComplexEquiv (ι : Type) :
          EuclideanSpace ℝ (ι × Fin 3) ≃ᵐ ((ι → ℝ) × (ι → ℂ)) :=
        (MeasurableEquiv.toLp 2 ((ι × Fin 3) → ℝ)).symm |>.trans
          (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (spatialRealComplexIndex ι).symm) |>.trans
          (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)) |>.trans
          ((MeasurableEquiv.refl (ι → ℝ)).prodCongr (complexRealCoordinates ι).symm)
      let physicalSpatialEquiv (d : ℕ) : CoordinateSpace (d + 1) 3 ≃ᵐ
          ((Fin (d + 1) → ℝ) × (Option (Fin d) → ℂ)) :=
        (spatialRealComplexEquiv (Fin (d + 1))).trans
          ((MeasurableEquiv.refl _).prodCongr
            (MeasurableEquiv.piCongrLeft (fun _ => ℂ) (finSuccEquiv d)))
      let energyComplexTime (z : CoordinateSpace 1 3) : ℂ :=
        (z (0, 1) : ℂ) + Complex.I * (z (0, 2) : ℂ)
      let physicalBackground (d : ℕ) (x : CoordinateSpace (d + 2) 3) : ℝ :=
        ‖phi (physicalToNullCurrentPoint d x).2‖ ^ 2
      let physicalLatticeCurrent {d : ℕ} {ι : Type} [Fintype ι]
          (R : SpatialSpace d ≃L[ℝ] SpatialSpace d)
          (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
          CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ) :=
        rotatedCurrent (nullRotation d) (nullIndexedCurrent
          (fun q => latticeRegularizedCurrent R h a κ cR cI v q.1 q.2))
      let sideHundredLattice {d : ℕ}
          (R : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) :
          (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ) :=
        R.trans ((LinearEquiv.smulOfNeZero ℝ (Fin (d + 1) → ℝ) 100 (by norm_num)).toContinuousLinearEquiv)
      let spatialPiCoordinates (d : ℕ) : SpatialSpace d ≃L[ℝ] (Fin (d + 1) → ℝ) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).trans
          (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (d + 1) => ℝ) (finSuccEquiv d).symm)
      let spatialFramePi {d : ℕ} (R : SpatialSpace d ≃L[ℝ] SpatialSpace d) :
          (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ) :=
        (spatialPiCoordinates d).symm.trans (R.trans (spatialPiCoordinates d))
      let awayZeroBump (a : ℝ) (ha : 0 < a) : ContDiffBump (0 : ℂ) := {
        rIn := a / 4
        rOut := a / 2
        rIn_pos := by positivity
        rIn_lt_rOut := by linarith }
      let awayZeroCutoff (a : ℝ) (ha : 0 < a) (z : ℂ) : ℝ := 1 - awayZeroBump a ha z
      let awayZeroExtension {E F : Type} [SMul ℝ F] (a : ℝ) (ha : 0 < a) (Y : E → ℂ) (f : E → F) : E → F :=
        fun x => awayZeroCutoff a ha (Y x) • f x
      let physicalNullHeight (d : ℕ) (x : CoordinateSpace (d + 2) 3) : ℂ :=
        (physicalToNullCurrentPoint d x).2 none
      let extendedPhysicalLatticeCurrent {d : ℕ} {ι : Type} [Fintype ι]
          (R : SpatialSpace d ≃L[ℝ] SpatialSpace d) (h a : ℝ) (ha : 0 < a)
          (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :=
        awayZeroExtension a ha (physicalNullHeight d) (physicalLatticeCurrent R h a κ cR cI v)
      let extendedPhysicalBackground (d : ℕ) (a : ℝ) (ha : 0 < a) :=
        awayZeroExtension a ha (physicalNullHeight d) (physicalBackground d)
      let physicalEnergyAnnulus (a : ℝ) : Set (CoordinateSpace 1 3) :=
        {z | a < ‖energyComplexTime z‖ ∧ ‖energyComplexTime z‖ < 4}
      let packetSpatialBasis {d : ℕ} (R : SpatialSpace d ≃L[ℝ] SpatialSpace d) :
          Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ) :=
        (Pi.basisFun ℝ (Fin (d + 1))).map (sideHundredLattice (spatialFramePi R)).toLinearEquiv
      let dropFourthLinear (m : ℕ) : CoordinateSpace m 4 →ₗ[ℝ] CoordinateSpace m 3 := {
        toFun x := WithLp.toLp 2 (fun i => x (i.1, i.2.castSucc))
        map_add' x y := by ext i; rfl
        map_smul' c x := by ext i; rfl }
      let dropFourth (m : ℕ) : CoordinateSpace m 4 →L[ℝ] CoordinateSpace m 3 :=
        (dropFourthLinear m).toContinuousLinearMap
      let packetPaddedEmbedding (n : ℕ) (p : CoordinateSpace 1 3 × CoordinateSpace (n + 2) 4) :
          CoordinateSpace (n + 3) 3 := fiberEmbedding (n + 2) 3 p.1 (dropFourth (n + 2) p.2)
      let packetPaddedBackground (n : ℕ) (a : ℝ) (ha : 0 < a) (lam : ℝ)
          (p : CoordinateSpace 1 3 × CoordinateSpace (n + 2) 4) : ℝ :=
        lam * extendedPhysicalBackground (n + 1) a ha (packetPaddedEmbedding n p)
      let packetPaddedSource {n : ℕ} {ι : Type} [Fintype ι]
          (R : SpatialSpace (n + 1) ≃L[ℝ] SpatialSpace (n + 1))
          (h a : ℝ) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ) (lam : ℝ)
          (p : CoordinateSpace 1 3 × CoordinateSpace (n + 2) 4) : ℝ :=
        lam * (extendedPhysicalLatticeCurrent R h a ha κ cR cI v (packetPaddedEmbedding n p) 0 0).re
      let Z := EuclideanSpace ℝ (Fin 1 × Fin 3)
      let X := EuclideanSpace ℝ (Fin (n+2) × Fin 4)
      let q (x : X) := physicalSpatialEquiv (n+1) (dropFourth (n+2) x)
      let A := physicalEnergyAnnulus a
      let r₀ (z : Z) (x : X) := physicalFiberDefining (1/10) a (energyComplexTime z) (q x).2
      let P := Fin (n+2) → ℝ
      let V := Option (Fin (n+1)) → ℂ
      let b := (packetSpatialBasis R).prod (Pi.basisFun ℝ (Fin (n+2)))
      ∀ p, p ∈ S ↔
        let ⟨u,z₀,x₀⟩ := p
        z₀ ∈ A ∧ r₀ z₀ x₀ ≤ 0 ∧
        ∃ e : X ≃L[ℝ] (P × P) × V,
          (∀ x, e x = (((q x).1,fun i => x (i,Fin.last 3)), (q x).2)) ∧
          ∃ (K : Z → Set V) (r B F : Z → X → ℝ),
          (∀ z, (K z,r z,B z,F z) ∈ (dirichletData e b).exists.choose) ∧
          (∀ z, u z ∈ (dirichletSolutions e b (r z) (B z) (F z)).exists.choose) ∧
          (∀ z ∈ A, (∀ x, r z x ≤ 0 ↔ r₀ z x ≤ 0) ∧
            (∀ x, r₀ z x ≤ 0 → r z =ᶠ[𝓝 x] r₀ z) ∧
            B z = (fun x => packetPaddedBackground n a ha lam (z,x)) ∧
            F z = (fun x => packetPaddedSource R h a ha κ cR cI v lam (z,x))) ∧
          (∀ w ∈ A, ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall w ρ ⊆ A ∧
            ∃ C c : ℝ, 0 < c ∧ c ≤ C ∧ ∀ z ∈ Metric.closedBall w ρ, ∀ x, r₀ z x ≤ 0 →
              C * r₀ z x ≤ u z x ∧ u z x ≤ c * r₀ z x) :=
  characterizeSet _
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5500 in
theorem smoothPatches (n : ℕ) (a : ℝ) (u : EuclideanSpace ℝ (Fin 1 × Fin 3) → EuclideanSpace ℝ (Fin (n+2) × Fin 4) → ℝ) (z₀ : EuclideanSpace ℝ (Fin 1 × Fin 3)) (x₀ : EuclideanSpace ℝ (Fin (n+2) × Fin 4)) :
    ∃! S : Set (Set (EuclideanSpace ℝ (Fin 1 × Fin 3) × EuclideanSpace ℝ (Fin (n+2) × Fin 4)) × (EuclideanSpace ℝ (Fin 1 × Fin 3) × EuclideanSpace ℝ (Fin (n+2) × Fin 4) → ℝ)),
      let Index (d : ℕ) := Option (Option (Fin d))
      let phi {d : ℕ} (z : Index d → ℂ) : ℂ :=
        z (some none) + (∑ i, z (some (some i)) * z (some (some i))) / (2 * z none)
      let ratio {d : ℕ} (z : Index d → ℂ) : Fin d → ℂ :=
        fun i => z (some (some i)) / z none
      let fiberMap {d : ℕ} (w a : ℝ) (z : Index d → ℂ) : Option (Fin d) → ℂ :=
        fun
        | none => 10 * phi z / (a : ℂ)
        | some i => ratio z i / (w : ℂ)
      let fiberDefining {d : ℕ} (w a : ℝ) (z : Index d → ℂ) : ℝ :=
        (∑ i, ‖fiberMap w a z i‖ ^ 2) - 1
      let CoordinateSpace (m s : ℕ) := EuclideanSpace ℝ (Fin m × Fin s)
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
      let complexRealCoordinates (ι : Type) : (ι → ℂ) ≃ᵐ (ι × Fin 2 → ℝ) :=
        (MeasurableEquiv.piCongrRight (fun _ : ι => Complex.measurableEquivPi)).trans
          (MeasurableEquiv.curry ι (Fin 2) ℝ).symm
      let spatialRealComplexIndex (ι : Type) : (ι ⊕ (ι × Fin 2)) ≃ (ι × Fin 3) := {
        toFun := Sum.elim (fun i => (i, 0)) (fun p => (p.1, p.2.succ))
        invFun p := Fin.cases (Sum.inl p.1) (fun j => Sum.inr (p.1, j)) p.2
        left_inv p := by cases p <;> rfl
        right_inv p := by rcases p with ⟨i, j⟩; refine Fin.cases ?_ (fun j => ?_) j <;> rfl }
      let spatialRealComplexEquiv (ι : Type) :
          EuclideanSpace ℝ (ι × Fin 3) ≃ᵐ ((ι → ℝ) × (ι → ℂ)) :=
        (MeasurableEquiv.toLp 2 ((ι × Fin 3) → ℝ)).symm |>.trans
          (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (spatialRealComplexIndex ι).symm) |>.trans
          (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)) |>.trans
          ((MeasurableEquiv.refl (ι → ℝ)).prodCongr (complexRealCoordinates ι).symm)
      let physicalSpatialEquiv (d : ℕ) : CoordinateSpace (d + 1) 3 ≃ᵐ
          ((Fin (d + 1) → ℝ) × (Option (Fin d) → ℂ)) :=
        (spatialRealComplexEquiv (Fin (d + 1))).trans
          ((MeasurableEquiv.refl _).prodCongr
            (MeasurableEquiv.piCongrLeft (fun _ => ℂ) (finSuccEquiv d)))
      let energyComplexTime (z : CoordinateSpace 1 3) : ℂ :=
        (z (0, 1) : ℂ) + Complex.I * (z (0, 2) : ℂ)
      let physicalEnergyAnnulus (a : ℝ) : Set (CoordinateSpace 1 3) :=
        {z | a < ‖energyComplexTime z‖ ∧ ‖energyComplexTime z‖ < 4}
      let dropFourthLinear (m : ℕ) : CoordinateSpace m 4 →ₗ[ℝ] CoordinateSpace m 3 := {
        toFun x := WithLp.toLp 2 (fun i => x (i.1, i.2.castSucc))
        map_add' x y := by ext i; rfl
        map_smul' c x := by ext i; rfl }
      let dropFourth (m : ℕ) : CoordinateSpace m 4 →L[ℝ] CoordinateSpace m 3 :=
        (dropFourthLinear m).toContinuousLinearMap
      let Z := EuclideanSpace ℝ (Fin 1 × Fin 3)
      let X := EuclideanSpace ℝ (Fin (n+2) × Fin 4)
      let q (x : X) := physicalSpatialEquiv (n+1) (dropFourth (n+2) x)
      let A := physicalEnergyAnnulus a
      let r₀ (z : Z) (x : X) := physicalFiberDefining (1/10) a (energyComplexTime z) (q x).2
      ∀ p, p ∈ S ↔
        let ⟨O,g⟩ := p
        IsOpen O ∧ (z₀,x₀) ∈ O ∧ ContDiffOn ℝ ∞ g O ∧
          ∀ y ∈ O, y.1 ∈ A → r₀ y.1 y.2 ≤ 0 → g y = u y.1 y.2 :=
  characterizeSet _

def H1 : Prop :=
  (∀ (n : ℕ) (P V ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [FiniteDimensional ℝ V] [Nontrivial V],
    let E := EuclideanSpace ℝ (Fin n × Fin 4)
    ∀ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (K : Set V) (r ψ : E → ℝ) (α : ℝ),
    (K,r,ψ,α) ∈ (linearData e b).exists.choose →
    (linearBounds e b r ψ α).exists.choose.Nonempty) →
  ∀ (n : ℕ) (ι : Type) [Fintype ι],
    let E := EuclideanSpace ℝ (Option (Fin (n+1)))
    ∀ (R : E ≃L[ℝ] E) (h a : ℝ), 0 < h → ∀ ha : 0 < a,
    ∀ (k b c : ι → ℝ) (v : ι → Fin (n+1) → ℝ),
    let ξ := fun i => (WithLp.toLp 2 (fun j => Option.casesOn j
      (k i*(1-(∑ l, v i l*v i l)/2)/Real.sqrt 2) (fun l => k i*v i l)) : E)
    (∀ i j, ∃ m : ℤ, inner ℝ (ξ i) (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) =
      (m:ℝ)*(2*Real.pi)/100) → ∀ t : ℝ, 
    ∀ u z x, (u,z,x) ∈ (paddedFamilies n R h a ha k b c v t).exists.choose →
      (smoothPatches n a u z x).exists.choose.Nonempty

def H2 : Prop :=
  (∀ (n : ℕ) (ι : Type) [Fintype ι],
    let E := EuclideanSpace ℝ (Option (Fin (n+1)))
    ∀ (R : E ≃L[ℝ] E) (h a : ℝ), 0 < h → ∀ ha : 0 < a,
    ∀ (k b c : ι → ℝ) (v : ι → Fin (n+1) → ℝ),
    let ξ := fun i => (WithLp.toLp 2 (fun j => Option.casesOn j
      (k i*(1-(∑ l, v i l*v i l)/2)/Real.sqrt 2) (fun l => k i*v i l)) : E)
    (∀ i j, ∃ m : ℤ, inner ℝ (ξ i) (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) =
      (m:ℝ)*(2*Real.pi)/100) → ∀ t : ℝ, 
    ∀ u z x, (u,z,x) ∈ (paddedFamilies n R h a ha k b c v t).exists.choose →
      (smoothPatches n a u z x).exists.choose.Nonempty) →
  (∀ (n : ℕ) (P V ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [Nontrivial V],
    let E := EuclideanSpace ℝ (Fin n × Fin 4)
    ∀ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (K : Set V) (r B F : E → ℝ),
    (K,r,B,F) ∈ (dirichletData e b).exists.choose →
    (dirichletSolutions e b r B F).exists.choose.Nonempty) →
  ∀ (n : ℕ) (ι : Type) [Fintype ι],
    let E := EuclideanSpace ℝ (Option (Fin (n+1)))
    ∀ (R : E ≃L[ℝ] E) (h a : ℝ), 0 < h → 0 < a → a ≤ 1/4 →
    ∀ (k b c : ι → ℝ) (v : ι → Fin (n+1) → ℝ),
    let ξ := fun i => (WithLp.toLp 2 (fun j => Option.casesOn j
      (k i*(1-(∑ l, v i l*v i l)/2)/Real.sqrt 2) (fun l => k i*v i l)) : E)
    (∀ i j, ∃ m : ℤ, inner ℝ (ξ i) (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) =
      (m:ℝ)*(2*Real.pi)/100) → ∀ t : ℝ, 0 < t →
    (packetPotentials n R h a k b c v t).exists.choose.Nonempty

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
theorem main : H1 → H2 → OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1.H3 :=
  fun h k a b => k (h a) b

end OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H3_R1
