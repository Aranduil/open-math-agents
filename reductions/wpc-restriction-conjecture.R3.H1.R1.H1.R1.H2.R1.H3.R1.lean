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
namespace OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H2_R1_H3_R1

open OMA.R_wpc_restriction_conjecture_R3_H1_R1 OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1 OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H2_R1
open scoped BoundedContinuousFunction
set_option maxRecDepth 3500 in
set_option maxHeartbeats 1600000 in
theorem boundaryRadii {n : ℕ} {P V ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : EuclideanSpace ℝ (Fin n × Fin 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (r B F : EuclideanSpace ℝ (Fin n × Fin 4) → ℝ) (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin n × Fin 4)) :
    ∃! S : Set (ℝ),
      let E := EuclideanSpace ℝ (Fin n × Fin 4)
      let per (f : E → ℝ) := ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
        f (e.symm ((e x).1 + (l : P),(e x).2)) = f x
      letI : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
      letI : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

      let Ω := {x | r x < 0}
      let D := {x | r x ≤ 0}
      let inc : Ω ⊆ D := fun x hx => (show r x < 0 from hx).le
      let pairs := {p : D × D // p.1 ≠ p.2}
      let holder (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
        {p : (D →ᵇ Y) × (pairs →ᵇ Y) //
         ∀ q : pairs, (dist q.val.1 q.val.2)^α • p.2 q = p.1 q.val.1 - p.1 q.val.2}
      ∀ x, x ∈ S ↔
        let δ := x
        0 < δ ∧ ∀ ε > 0, ∃ C > 0, ∀ t u, (t,u) ∈ (pathSolutions e b r B F).exists.choose →
          ∀ T : holder (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ),
            let A := fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B y + u y)))
            (∀ y : D, T.val.1 y = A y) →
            (∀ y ∈ Metric.closedBall x₀ δ, r y ≤ 0 → ‖A y‖ ≤ ε*‖T.val‖+C) ∧
            (∀ y ∈ Metric.closedBall x₀ δ, r y ≤ 0 → ∀ z ∈ Metric.closedBall x₀ δ, r z ≤ 0 →
              ‖A y-A z‖ ≤ (ε*‖T.val‖+C)*dist y z^α) :=
  characterizeSet _


def H1 : Prop :=
  (∀ (n : ℕ) (P V ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι],
    let E := EuclideanSpace ℝ (Fin (n+1) × Fin 4)
    ∀ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (K : Set V) (r B F : E → ℝ),
    (K,r,B,F) ∈ (dirichletData e b).exists.choose → {x | r x ≤ 0}.Nonempty →
    (pathBounds e b r B F).exists.choose.Nonempty) →
  ∀ (n : ℕ) (P V ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι],
    let E := EuclideanSpace ℝ (Fin (n+1) × Fin 4)
    ∀ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (K : Set V) (r B F : E → ℝ),
    (K,r,B,F) ∈ (dirichletData e b).exists.choose → {x | r x ≤ 0}.Nonempty →
    ∃ α R l L M : ℝ, (α,R,l,L,M) ∈ (pathBounds e b r B F).exists.choose ∧
      ∀ x₀, r x₀ = 0 → (boundaryRadii e b r B F α x₀).exists.choose.Nonempty

def H2 : Prop :=
  (∀ (n : ℕ) (P V ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι],
    let E := EuclideanSpace ℝ (Fin (n+1) × Fin 4)
    ∀ (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (K : Set V) (r B F : E → ℝ),
    (K,r,B,F) ∈ (dirichletData e b).exists.choose → {x | r x ≤ 0}.Nonempty →
    ∃ α R l L M : ℝ, (α,R,l,L,M) ∈ (pathBounds e b r B F).exists.choose ∧
      ∀ x₀, r x₀ = 0 → (boundaryRadii e b r B F α x₀).exists.choose.Nonempty) →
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

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
theorem main : H1 → H2 → OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H2_R1.H3 :=
  fun h k a b => k (h a) b

end OMA.R_wpc_restriction_conjecture_R3_H1_R1_H1_R1_H2_R1_H3_R1
