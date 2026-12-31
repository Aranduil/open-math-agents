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
namespace OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H2_R1

open OMA.R_wpc_restriction_conjecture_R3_H1_R1 OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1
open scoped BoundedContinuousFunction
set_option maxRecDepth 3500 in
set_option maxHeartbeats 1600000 in
theorem pathSolutions {n : ℕ} {P V ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : EuclideanSpace ℝ (Fin n × Fin 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (r B F : EuclideanSpace ℝ (Fin n × Fin 4) → ℝ) :
    ∃! S : Set (ℝ × (EuclideanSpace ℝ (Fin n × Fin 4) → ℝ)),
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
      let per (f : E → ℝ) := ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
        f (e.symm ((e x).1 + (l : P),(e x).2)) = f x
      let ρ (t : ℝ) (x : E) := (1-t) * mooreDet n (quaternionHessian fourSlots (fun y => B y + r y) x) + t * F x
      ∀ x, x ∈ S ↔
        let ⟨t,u⟩ := x
        (t ∈ Icc (0:ℝ) 1) ∧
        (ContDiff ℝ 4 u) ∧
        (per u) ∧
        (∀ x, r x = 0 → u x = 0) ∧
        (∀ x, r x < 0 → (complexify (quaternionHessian fourSlots (fun z => B z + u z) x)).PosDef) ∧
        (∀ x, r x < 0 → mooreDet n (quaternionHessian fourSlots (fun z => B z + u z) x) = ρ t x) :=
  characterizeSet _

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1600000 in
theorem pathBounds {n : ℕ} {P V ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : EuclideanSpace ℝ (Fin n × Fin 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (r B F : EuclideanSpace ℝ (Fin n × Fin 4) → ℝ) :
    ∃! S : Set (ℝ × ℝ × ℝ × ℝ × ℝ),
      let E := EuclideanSpace ℝ (Fin n × Fin 4)
      let mkQ (r i j k : ℝ) : _root_.Quaternion ℝ := ⟨r, i, j, k⟩
      let Q := Quaternion ℝ
      let gradientMap {m s : Type} [Fintype s] (e : s → Q)
          (ξ : m × s → ℝ) (a : m) : Q := ∑ α, ξ (a, α) • e α
      let hessianMap {m s : Type} [Fintype s] (e : s → Q)
          (H : Matrix (m × s) (m × s) ℝ) : Matrix m m Q :=
        fun a b => ∑ α, ∑ β, H (a, α) (b, β) • (e α * star (e β))
      let outer {m : Type} (g : m → Q) : Matrix m m Q :=
        fun a b => g a * star (g b)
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
      let per (f : E → ℝ) := ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
        f (e.symm ((e x).1 + (l : P),(e x).2)) = f x
      let ρ (t : ℝ) (x : E) := (1-t) * mooreDet n (quaternionHessian fourSlots (fun y => B y + r y) x) + t * F x
      ∀ x, x ∈ S ↔
        let ⟨α,R,l,L,M⟩ := x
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
        0 < α ∧ α < 1 ∧ 0 < R ∧ 0 < l ∧ 0 ≤ L ∧ 0 ≤ M ∧
        (∀ t u, (t,u) ∈ (pathSolutions e b r B F).exists.choose →
          ∃ U : jets, max ‖U.val.1‖ (max ‖U.val.2.1‖ ‖U.val.2.2.val‖) ≤ R ∧
            (∀ y : D, U.val.1 y = B y + u y) ∧
            (∀ y : D, U.val.2.1 y = fderiv ℝ (fun z => B z + u z) y) ∧
            (∀ y : D, U.val.2.2.val.1 y = fderiv ℝ (fderiv ℝ (fun z => B z + u z)) y)) ∧
        (∀ t u, (t,u) ∈ (pathSolutions e b r B F).exists.choose →
          ∀ y, r y < 0 → ∀ v : E,
            let a := mooreDifferential n (quaternionHessian fourSlots (fun z => B z + u z) y)
              (outer (gradientMap fourSlots v))
            l*‖v‖^2 ≤ a ∧ a ≤ L*‖v‖^2) ∧
        (∀ t ∈ Icc (0:ℝ) 1, ∀ y, r y ≤ 0 → ‖fderiv ℝ (ρ t) y‖ ≤ M) ∧
        (∀ t ∈ Icc (0:ℝ) 1, ∀ y, r y ≤ 0 → ∀ z, r z ≤ 0 →
          ‖fderiv ℝ (ρ t) y-fderiv ℝ (ρ t) z‖ ≤ M*dist y z^α) :=
  characterizeSet _

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1600000 in
theorem regularityData {n : ℕ} {P V ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : EuclideanSpace ℝ (Fin n × Fin 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    ∃! S : Set (Set V × (EuclideanSpace ℝ (Fin n × Fin 4) → ℝ) × (EuclideanSpace ℝ (Fin n × Fin 4) → ℝ) × (EuclideanSpace ℝ (Fin n × Fin 4) → ℝ) × (EuclideanSpace ℝ (Fin n × Fin 4) → ℝ)),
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
      let per (f : E → ℝ) := ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
        f (e.symm ((e x).1 + (l : P),(e x).2)) = f x
      ∀ x, x ∈ S ↔
        let ⟨K,r,B,f,ψ⟩ := x
        (1 ≤ n) ∧
        (IsCompact K) ∧
        (ContDiff ℝ ∞ r) ∧
        (per r) ∧
        (∀ x, r x ≤ 0 → (e x).2 ∈ K) ∧
        (∀ x, r x = 0 → fderiv ℝ r x ≠ 0) ∧
        (∀ x, r x ≤ 0 → (complexify (quaternionHessian fourSlots r x)).PosDef) ∧
        (ContDiff ℝ ∞ B) ∧
        (ContDiff ℝ ∞ f) ∧
        (ContDiff ℝ 3 ψ) ∧
        (per B) ∧
        (per f) ∧
        (per ψ) ∧
        (∀ x, r x = 0 → ψ x = B x) ∧
        (∀ x, r x ≤ 0 → (complexify (quaternionHessian fourSlots ψ x)).PosDef) ∧
        (∀ x, r x ≤ 0 → mooreDet n (quaternionHessian fourSlots ψ x) = f x) :=
  characterizeSet _

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1600000 in
theorem representatives {n : ℕ} {P V ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : EuclideanSpace ℝ (Fin n × Fin 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (r ψ : EuclideanSpace ℝ (Fin n × Fin 4) → ℝ) :
    ∃! S : Set (EuclideanSpace ℝ (Fin n × Fin 4) → ℝ),
      let E := EuclideanSpace ℝ (Fin n × Fin 4)
      let per (f : E → ℝ) := ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
        f (e.symm ((e x).1 + (l : P),(e x).2)) = f x
      ∀ x, x ∈ S ↔
        let g := x
        (ContDiff ℝ ∞ g) ∧
        (per g) ∧
        (∀ x, r x ≤ 0 → g x = ψ x) ∧
        (∀ x, r x ≤ 0 → fderiv ℝ g x = fderiv ℝ ψ x) ∧
        (∀ x, r x ≤ 0 → fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ ψ) x) :=
  characterizeSet _


def H1 : Prop :=
  ∀ (n : ℕ) (P V ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι],
    let E := EuclideanSpace ℝ (Fin (n+1) × Fin 4)
    ∀ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (K : Set V) (r B F : E → ℝ),
    (K,r,B,F) ∈ (dirichletData e b).exists.choose → {x | r x ≤ 0}.Nonempty →
    (pathBounds e b r B F).exists.choose.Nonempty

def H2 : Prop :=
  (∀ (n : ℕ) (P V ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [FiniteDimensional ℝ V] [Nontrivial V],
    let E := EuclideanSpace ℝ (Fin n × Fin 4)
    ∀ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (K : Set V) (r ψ : E → ℝ) (α : ℝ),
    (K,r,ψ,α) ∈ (linearData e b).exists.choose →
    (linearBounds e b r ψ α).exists.choose.Nonempty) →
  ∀ (n : ℕ) (P V ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [FiniteDimensional ℝ V] [Nontrivial V],
    let E := EuclideanSpace ℝ (Fin n × Fin 4)
    ∀ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (K : Set V) (r B f ψ : E → ℝ),
    (K,r,B,f,ψ) ∈ (regularityData e b).exists.choose →
    (representatives e b r ψ).exists.choose.Nonempty

def H3 : Prop :=
  (∀ (n : ℕ) (P V ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι],
    let E := EuclideanSpace ℝ (Fin (n+1) × Fin 4)
    ∀ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (K : Set V) (r B F : E → ℝ),
    (K,r,B,F) ∈ (dirichletData e b).exists.choose → {x | r x ≤ 0}.Nonempty →
    (pathBounds e b r B F).exists.choose.Nonempty) →
  (∀ (n : ℕ) (P V ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [FiniteDimensional ℝ V] [Nontrivial V],
    let E := EuclideanSpace ℝ (Fin n × Fin 4)
    ∀ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (K : Set V) (r B f ψ : E → ℝ),
    (K,r,B,f,ψ) ∈ (regularityData e b).exists.choose →
    (representatives e b r ψ).exists.choose.Nonempty) →
  ∀ (n : ℕ) (P V ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V],
    let E := EuclideanSpace ℝ (Fin (n+1) × Fin 4)
    ∀ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (K : Set V) (r B F : E → ℝ),
    (K,r,B,F) ∈ (dirichletData e b).exists.choose → {x | r x ≤ 0}.Nonempty →
    let S := Prod.fst '' (pathSolutions e b r B F).exists.choose
    (∀ t ∈ S, ∀ᶠ s in 𝓝 t, s ∈ Icc (0:ℝ) 1 → s ∈ S) → Icc (0:ℝ) 1 ⊆ S

def H4 : Prop :=
  (∀ (n : ℕ) (P V ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [FiniteDimensional ℝ V] [Nontrivial V],
    let E := EuclideanSpace ℝ (Fin n × Fin 4)
    ∀ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (K : Set V) (r ψ : E → ℝ) (α : ℝ),
    (K,r,ψ,α) ∈ (linearData e b).exists.choose →
    (linearBounds e b r ψ α).exists.choose.Nonempty) →
  (∀ (n : ℕ) (P V ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V],
    let E := EuclideanSpace ℝ (Fin (n+1) × Fin 4)
    ∀ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (K : Set V) (r B F : E → ℝ),
    (K,r,B,F) ∈ (dirichletData e b).exists.choose → {x | r x ≤ 0}.Nonempty →
    let S := Prod.fst '' (pathSolutions e b r B F).exists.choose
    (∀ t ∈ S, ∀ᶠ s in 𝓝 t, s ∈ Icc (0:ℝ) 1 → s ∈ S) → Icc (0:ℝ) 1 ⊆ S) →
  (∀ (n : ℕ) (P V ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [FiniteDimensional ℝ V] [Nontrivial V],
    let E := EuclideanSpace ℝ (Fin n × Fin 4)
    ∀ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (K : Set V) (r B f ψ : E → ℝ),
    (K,r,B,f,ψ) ∈ (regularityData e b).exists.choose →
    (representatives e b r ψ).exists.choose.Nonempty) →
  ∀ (n : ℕ) (P V ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [Nontrivial V],
    let E := EuclideanSpace ℝ (Fin n × Fin 4)
    ∀ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (K : Set V) (r B F : E → ℝ),
    (K,r,B,F) ∈ (dirichletData e b).exists.choose →
    (dirichletSolutions e b r B F).exists.choose.Nonempty

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1.H2 :=
  fun d s c f a => f a (c d (s a)) (s a)

end OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H2_R1
