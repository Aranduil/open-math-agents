import OMAReductions.R_wpc_local_smoothing_conjecture_R4_H1_R1
/-
改编自 OpenAI 的 Local smoothing for the Euclidean wave equation
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI
及 @laurilehtinen 的 Lean 4.33.1 移植 https://github.com/lefttosolve2/open-math-agents/pull/383245
Apache-2.0。按内核依赖重组，改写方程与估计之间的接口。
-/
open MeasureTheory Set Module
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexOrder MatrixOrder Topology ENNReal
noncomputable section
namespace OMA.R_wpc_local_smoothing_conjecture_R4_H1_R1_H1_R1

open OMA.R_wpc_local_smoothing_conjecture_R4 OMA.R_wpc_local_smoothing_conjecture_R4_H1_R1
open scoped BoundedContinuousFunction
set_option maxRecDepth 3500 in
set_option maxHeartbeats 1600000 in
theorem smoothData {n : ℕ} {P V ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : EuclideanSpace ℝ (Fin n × Fin 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    ∃! S : Set (Set V × (EuclideanSpace ℝ (Fin n × Fin 4) → ℝ) × (EuclideanSpace ℝ (Fin n × Fin 4) → ℝ) × (EuclideanSpace ℝ (Fin n × Fin 4) → ℝ)),
      let E := EuclideanSpace ℝ (Fin n × Fin 4)
      let mkQ (r i j k : ℝ) : _root_.Quaternion ℝ := ⟨r, i, j, k⟩
      let Q := Quaternion ℝ
      let hessianMap {m s : Type} [Fintype s] (e : s → Q)
          (H : Matrix (m × s) (m × s) ℝ) : Matrix m m Q :=
        fun a b => ∑ α, ∑ β, H (a, α) (b, β) • (e α * star (e β))
      let fourSlots : Fin 4 → Q := ![1, mkQ 0 1 0 0, mkQ 0 0 1 0, mkQ 0 0 0 1]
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
      let per (f : E → ℝ) := ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
        f (e.symm ((e x).1 + (l : P),(e x).2)) = f x
      ∀ x, x ∈ S ↔
        let ⟨K,r,ψ,g⟩ := x
        (1 ≤ n) ∧
        (IsCompact K) ∧
        (ContDiff ℝ ∞ r) ∧
        (per r) ∧
        (∀ x, r x ≤ 0 → (e x).2 ∈ K) ∧
        (∀ x, r x = 0 → fderiv ℝ r x ≠ 0) ∧
        (ContDiff ℝ ∞ ψ) ∧
        (per ψ) ∧
        (∀ x, r x ≤ 0 → (complexify (quaternionHessian fourSlots ψ x)).PosDef) ∧
        (ContDiff ℝ ∞ g) ∧
        (per g) :=
  characterizeSet _

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1600000 in
theorem smoothSolutions {n : ℕ} {P V ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : EuclideanSpace ℝ (Fin n × Fin 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (r ψ g : EuclideanSpace ℝ (Fin n × Fin 4) → ℝ) (q : ℕ) :
    ∃! S : Set (EuclideanSpace ℝ (Fin n × Fin 4) → ℝ),
      let E := EuclideanSpace ℝ (Fin n × Fin 4)
      let mkQ (r i j k : ℝ) : _root_.Quaternion ℝ := ⟨r, i, j, k⟩
      let Q := Quaternion ℝ
      let hessianMap {m s : Type} [Fintype s] (e : s → Q)
          (H : Matrix (m × s) (m × s) ℝ) : Matrix m m Q :=
        fun a b => ∑ α, ∑ β, H (a, α) (b, β) • (e α * star (e β))
      let fourSlots : Fin 4 → Q := ![1, mkQ 0 1 0 0, mkQ 0 0 1 0, mkQ 0 0 0 1]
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
      let mooreLinearization {n : ℕ}
          (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
          (f : CoordinateSpace n 4 → ℝ) (x : CoordinateSpace n 4) : ℝ :=
        mooreDifferential n (A x) (quaternionHessian fourSlots f x)
      let per (f : E → ℝ) := ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
        f (e.symm ((e x).1 + (l : P),(e x).2)) = f x
      ∀ x, x ∈ S ↔
        let u := x
        (ContDiff ℝ q u) ∧
        (per u) ∧
        (∀ x, r x = 0 → u x = 0) ∧
        (∀ x, r x < 0 → mooreLinearization (quaternionHessian fourSlots ψ) u x = g x) :=
  characterizeSet _

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1600000 in
theorem schauderData {n : ℕ} {P V ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    ∃! S : Set (Set V × (EuclideanSpace ℝ (Fin n) → ℝ)),
      let E := EuclideanSpace ℝ (Fin n)
      let per (f : E → ℝ) := ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
        f (e.symm ((e x).1 + (l : P),(e x).2)) = f x
      ∀ x, x ∈ S ↔
        let ⟨K,r⟩ := x
        (3 ≤ n) ∧
        (IsCompact K) ∧
        (ContDiff ℝ 3 r) ∧
        (per r) ∧
        (∀ x, r x ≤ 0 → (e x).2 ∈ K) ∧
        (∀ x, r x = 0 → fderiv ℝ r x ≠ 0) :=
  characterizeSet _

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1600000 in
theorem schauderBounds {n : ℕ} {P V ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (r : EuclideanSpace ℝ (Fin n) → ℝ) (α ell Λ N : ℝ) :
    ∃! S : Set (ℝ),
      let E := EuclideanSpace ℝ (Fin n)
      let per (f : E → ℝ) := ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
        f (e.symm ((e x).1 + (l : P),(e x).2)) = f x
      let Ω := {x | r x < 0}
      let D := {x | r x ≤ 0}
      let inc : Ω ⊆ D := fun x hx => (show r x < 0 from hx).le
      let pairs := {p : D × D // p.1 ≠ p.2}
      let holder (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
        {p : (D →ᵇ Y) × (pairs →ᵇ Y) //
         ∀ q : pairs, (dist q.val.1 q.val.2)^α • p.2 q = p.1 q.val.1 - p.1 q.val.2}
      let ext0 {Y : Type} [NormedAddCommGroup Y] (f : D →ᵇ Y) (x : E) : Y := by
        classical
        exact if hx : x ∈ D then f ⟨x,hx⟩ else 0
      let jets := {p : (D →ᵇ ℝ) × (D →ᵇ (E →L[ℝ] ℝ)) × holder (E →L[ℝ] E →L[ℝ] ℝ) //
        (∀ x (hx : x ∈ Ω), HasFDerivAt (ext0 p.1) (p.2.1 ⟨x, inc hx⟩) x) ∧
        (∀ x (hx : x ∈ Ω), HasFDerivAt (ext0 p.2.1) (p.2.2.val.1 ⟨x, inc hx⟩) x)}
      ∀ x, x ∈ S ↔
        let C := x
        0 < C ∧ ∀ A : E → E →L[ℝ] E, Continuous A →
          (∀ x, r x ≤ 0 → (A x).toLinearMap.IsSymmetric) →
          (∀ x, r x ≤ 0 → ∀ v : E, ell*‖v‖^2 ≤ inner ℝ v (A x v)) →
          (∀ x, r x ≤ 0 → ∀ v : E, inner ℝ v (A x v) ≤ Λ*‖v‖^2) →
          (∀ x, r x ≤ 0 → ‖A x‖ ≤ N) →
          (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 → ‖A x-A y‖ ≤ N*dist x y^α) →
          ∀ u : E → ℝ, ContDiff ℝ 3 u → per u →
          (∀ x, r x = 0 → u x = 0) →
          ∀ (F : E → ℝ) (B : ℝ), 0 ≤ B →
          (∀ x, r x ≤ 0 → |F x| ≤ B) →
          (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 → |F x-F y| ≤ B*dist x y^α) →
          (∀ x, r x ≤ 0 → LinearMap.trace ℝ E ((A x).comp (fderiv ℝ (gradient u) x)).toLinearMap = F x) →
          ∀ U : jets, (∀ y : D, U.val.1 y = u y) →
          (∀ y : D, U.val.2.1 y = fderiv ℝ u y) →
          (∀ y : D, U.val.2.2.val.1 y = fderiv ℝ (fderiv ℝ u) y) →
          max ‖U.val.1‖ (max ‖U.val.2.1‖ ‖U.val.2.2.val‖) ≤ C*(B+‖U.val.1‖) :=
  characterizeSet _


def H1 : Prop :=
  ∀ (n : ℕ) (P V ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [FiniteDimensional ℝ V] [Nontrivial V],
    let E := EuclideanSpace ℝ (Fin n × Fin 4)
    ∀ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (K : Set V) (r ψ g : E → ℝ),
    (K,r,ψ,g) ∈ (smoothData e b).exists.choose →
    ∀ q : ℕ, 2 ≤ q → (smoothSolutions e b r ψ g q).exists.choose.Nonempty

def H2 : Prop :=
  ∀ (n : ℕ) (P V ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι],
    let E := EuclideanSpace ℝ (Fin n)
    ∀ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (K : Set V) (r : E → ℝ),
    (K,r) ∈ (schauderData e b).exists.choose →
    ∀ α l L N : ℝ, 0 < α → α < 1 → 0 < l → 0 ≤ L → 0 ≤ N →
    (schauderBounds e b r α l L N).exists.choose.Nonempty

def H3 : Prop :=
  (∀ (n : ℕ) (P V ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [FiniteDimensional ℝ V] [Nontrivial V],
    let E := EuclideanSpace ℝ (Fin n × Fin 4)
    ∀ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (K : Set V) (r ψ g : E → ℝ),
    (K,r,ψ,g) ∈ (smoothData e b).exists.choose →
    ∀ q : ℕ, 2 ≤ q → (smoothSolutions e b r ψ g q).exists.choose.Nonempty) →
  (∀ (n : ℕ) (P V ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι],
    let E := EuclideanSpace ℝ (Fin n)
    ∀ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (K : Set V) (r : E → ℝ),
    (K,r) ∈ (schauderData e b).exists.choose →
    ∀ α l L N : ℝ, 0 < α → α < 1 → 0 < l → 0 ≤ L → 0 ≤ N →
    (schauderBounds e b r α l L N).exists.choose.Nonempty) →
  ∀ (n : ℕ) (P V ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [FiniteDimensional ℝ V] [Nontrivial V],
    let E := EuclideanSpace ℝ (Fin n × Fin 4)
    ∀ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (K : Set V) (r ψ : E → ℝ) (α : ℝ),
    (K,r,ψ,α) ∈ (linearData e b).exists.choose →
    (linearBounds e b r ψ α).exists.choose.Nonempty

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → OMA.R_wpc_local_smoothing_conjecture_R4_H1_R1.H1 :=
  fun h k f => f h k

end OMA.R_wpc_local_smoothing_conjecture_R4_H1_R1_H1_R1
