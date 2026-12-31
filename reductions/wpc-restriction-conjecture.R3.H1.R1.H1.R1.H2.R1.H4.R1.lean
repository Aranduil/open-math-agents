import OMAReductions.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H2_R1
/-
改编自 OpenAI 的 Local smoothing for the Euclidean wave equation
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI
及 @laurilehtinen 的 Lean 4.33.1 移植 https://github.com/lefttosolve2/open-math-agents/pull/383245
Apache-2.0。按内核依赖重组，改写方程与估计之间的接口。
-/
open MeasureTheory Set Module
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexOrder MatrixOrder Topology ENNReal
noncomputable section
namespace OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H2_R1_H4_R1

open OMA.R_wpc_restriction_conjecture_R3_H1_R1 OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1 OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H2_R1
open scoped BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 180000 in
set_option synthInstance.maxSize 1500 in
set_option maxRecDepth 3500 in
set_option maxHeartbeats 1600000 in
theorem curveData {n : ℕ} {P V ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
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
        (ContDiff ℝ 2 ψ) ∧
        (per ψ) ∧
        (ContDiff ℝ ∞ B) ∧
        (ContDiff ℝ ∞ f) ∧
        (∀ x, r x ≤ 0 → (complexify (quaternionHessian fourSlots ψ x)).PosDef) ∧
        (∀ x, r x ≤ 0 → mooreDet n (quaternionHessian fourSlots ψ x) = f x) ∧
        (∃ α : ℝ,
        let Ω := {x | r x < 0}
        let D := {x | r x ≤ 0}
        let inc : Ω ⊆ D := fun x hx => (show r x < 0 from hx).le
        let pairs := {p : D × D // p.1 ≠ p.2}
        let ext0 {Y : Type} [NormedAddCommGroup Y] (f : D →ᵇ Y) (x : E) : Y := by
          classical
          exact if hx : x ∈ D then f ⟨x,hx⟩ else 0
        let Y := E →L[ℝ] E →L[ℝ] ℝ
        letI : NormedAddCommGroup Y := inferInstance
        letI : NormedSpace ℝ Y := inferInstance
        letI : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
        letI : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
        ∃ H : Submodule ℝ ((D →ᵇ Y) × (pairs →ᵇ Y)),
         (∀ p, p ∈ H ↔ ∀ q : pairs, (dist q.val.1 q.val.2)^α • p.2 q = p.1 q.val.1 - p.1 q.val.2) ∧
         letI : NormedAddCommGroup H := inferInstance
         letI : NormedSpace ℝ H := inferInstance
         ∃ J : Submodule ℝ ((D →ᵇ ℝ) × (D →ᵇ (E →L[ℝ] ℝ)) × H),
         (∀ p, p ∈ J ↔ (∀ x (hx : x ∈ Ω), HasFDerivAt (ext0 p.1) (p.2.1 ⟨x, inc hx⟩) x) ∧
            (∀ x (hx : x ∈ Ω), HasFDerivAt (ext0 p.2.1) (p.2.2.val.1 ⟨x, inc hx⟩) x)) ∧
         ∀ (φ : ℝ × E → E) (s : ℝ), 0 < s → ContDiff ℝ ∞ φ →
           (∀ x, φ (0,x) = x) → (∀ t : ℝ, |t| < s → Function.Bijective (fun x => φ (t,x))) →
           ContDiffOn ℝ ∞ (fun p : ℝ × E => Function.invFun (fun y => φ (p.1,y)) p.2) {p | |p.1| < s} →
           (∀ t (l : Submodule.span ℤ (Set.range b)) x,
             φ (t,x+e.symm ((l:P),0)) = φ (t,x)+e.symm ((l:P),0)) →
           (∀ t : ℝ, |t| < s → ∀ x, r (φ (t,x)) < 0 ↔ r x < 0) →
           (∀ t : ℝ, |t| < s → ∀ x, r (φ (t,x)) ≤ 0 ↔ r x ≤ 0) →
           ∃ U : ℝ → J, ContDiffAt ℝ 2 U (0 : ℝ) ∧
             ∀ᶠ t in 𝓝 0, ∀ x : D, (U t).val.1 x = ψ (φ (t,x)) - B (φ (t,x))) :=
  characterizeSet _

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1600000 in
theorem fourReps {n : ℕ} {P V ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : EuclideanSpace ℝ (Fin n × Fin 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (r ψ : EuclideanSpace ℝ (Fin n × Fin 4) → ℝ) :
    ∃! S : Set (EuclideanSpace ℝ (Fin n × Fin 4) → ℝ),
      let E := EuclideanSpace ℝ (Fin n × Fin 4)
      let per (f : E → ℝ) := ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
        f (e.symm ((e x).1 + (l : P),(e x).2)) = f x
      ∀ x, x ∈ S ↔
        let g := x
        (ContDiff ℝ 4 g) ∧
        (per g) ∧
        (∀ x, r x ≤ 0 → g x = ψ x) ∧
        (∀ x, r x ≤ 0 → fderiv ℝ g x = fderiv ℝ ψ x) ∧
        (∀ x, r x ≤ 0 → fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ ψ) x) :=
  characterizeSet _


def H1 : Prop :=
  ∀ (n : ℕ) (P V ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι],
    let E := EuclideanSpace ℝ (Fin n × Fin 4)
    ∀ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (K : Set V) (r B f ψ : E → ℝ),
    (K,r,B,f,ψ) ∈ (curveData e b).exists.choose →
    (fourReps e b r ψ).exists.choose.Nonempty

def H2 : Prop :=
  (∀ (n:ℕ)(P V ι:Type)[NormedAddCommGroup P][NormedSpace ℝ P]
   [NormedAddCommGroup V][NormedSpace ℝ V][Fintype ι],
   let E := EuclideanSpace ℝ (Fin n × Fin 4)
   ∀ (e:E ≃L[ℝ] P × V)(b:Basis ι ℝ P)(K:Set V)(r B f ψ:E→ℝ),
   (K,r,B,f,ψ) ∈ (curveData e b).exists.choose→
   (fourReps e b r ψ).exists.choose.Nonempty)→
  (∀ (n:ℕ)(P V ι:Type)[NormedAddCommGroup P][NormedSpace ℝ P]
   [NormedAddCommGroup V][NormedSpace ℝ V][Fintype ι][FiniteDimensional ℝ V][Nontrivial V],
   let E := EuclideanSpace ℝ (Fin n × Fin 4)
   ∀ (e:E ≃L[ℝ] P × V)(b:Basis ι ℝ P)(K:Set V)(r ψ:E→ℝ)(α:ℝ),
   (K,r,ψ,α) ∈ (linearData e b).exists.choose→
   (linearBounds e b r ψ α).exists.choose.Nonempty)→
  (∀ (n:ℕ)(P V ι:Type)[NormedAddCommGroup P][NormedSpace ℝ P]
   [NormedAddCommGroup V][NormedSpace ℝ V][Fintype ι][FiniteDimensional ℝ P][FiniteDimensional ℝ V][Nontrivial V],
   let E := EuclideanSpace ℝ (Fin (n+1) × Fin 4)
   ∀ (e:E ≃L[ℝ] P × V)(b:Basis ι ℝ P)(K:Set V)(r B F:E→ℝ),
   (K,r,B,F) ∈ (dirichletData e b).exists.choose→{x | r x≤0}.Nonempty→
   let S := Prod.fst '' (pathSolutions e b r B F).exists.choose
   (∀ t ∈ S,∀ᶠ s in 𝓝 t,s ∈ Icc (0:ℝ) 1→s ∈ S)→Icc (0:ℝ) 1 ⊆ S)→
  (∀ (n:ℕ)(P V ι:Type)[NormedAddCommGroup P][NormedSpace ℝ P]
   [NormedAddCommGroup V][NormedSpace ℝ V][Fintype ι][FiniteDimensional ℝ V][Nontrivial V],
   let E := EuclideanSpace ℝ (Fin n × Fin 4)
   ∀ (e:E ≃L[ℝ] P × V)(b:Basis ι ℝ P)(K:Set V)(r B f ψ:E→ℝ),
   (K,r,B,f,ψ) ∈ (regularityData e b).exists.choose→
   (representatives e b r ψ).exists.choose.Nonempty)→
  ∀ (n:ℕ)(P V ι:Type)[NormedAddCommGroup P][NormedSpace ℝ P]
   [NormedAddCommGroup V][NormedSpace ℝ V][Fintype ι][Nontrivial V],
   let E := EuclideanSpace ℝ (Fin n × Fin 4)
   ∀ (e:E ≃L[ℝ] P × V)(b:Basis ι ℝ P)(K:Set V)(r B F:E→ℝ),
   (K,r,B,F) ∈ (dirichletData e b).exists.choose→
   (dirichletSolutions e b r B F).exists.choose.Nonempty

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
theorem main : H1 → H2 → OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H2_R1.H4 :=
  fun h k => k h

end OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H2_R1_H4_R1
