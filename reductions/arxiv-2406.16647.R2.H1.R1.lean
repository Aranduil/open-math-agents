import OMAReductions.R_arxiv_2406_16647_R2
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real

open Set Topology unitInterval Graph

namespace OMA.R_arxiv_2406_16647_R2_H1_R1

def H1 : Prop :=
  ∀ (S : Type) [TopologicalSpace S],
  let P := EuclideanSpace ℝ (Fin 2)
  let bd := fun (T : Type) [TopologicalSpace T] =>
    {x : T | ¬ ∃ U : Set T, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ Metric.ball (0 : P) 1)}
  let B := fun D : Set S => Subtype.val '' bd D
  (CompactSpace S ∧ T2Space S ∧ ∀ x : S, ∃ U : Set S, ∃ V : Set (EuclideanHalfSpace 2),
    IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ Nonempty (U ≃ₜ V)) →
  ∀ (ι : Type) [Finite ι] (N Z : Set S) (D L : ι → Set S), N.Finite → IsClosed Z →
  (∀ i, Nonempty (Metric.closedBall (0 : P) 1 ≃ₜ D i)) →
  (∀ i, ∃ a b, (∃ f : unitInterval ≃ₜ L i, (f 0).1 = a ∧ (f 1).1 = b) ∧ D i ∩ N = {a,b} ∧
    a ∈ B (D i) ∧ b ∈ B (D i) ∧ L i ⊆ D i ∧
    ((L i \ {a,b} ⊆ D i \ B (D i) ∧ D i ∩ bd S ⊆ N) ∨ L i = D i ∩ bd S)) →
  (∀ i j, i ≠ j → D i ∩ D j ⊆ N) → (∀ i, D i ∩ Z ⊆ N) →
  ∀ F : Set S, Nonempty (Circle ≃ₜ F) → F ∩ Z ⊆ N → (∀ i, F ∩ L i ⊆ N) →
  ∃ h : S ≃ₜ S, (∀ n ∈ N, h n = n) ∧ (h '' F) ∩ Z ⊆ N ∧ ∀ i, (h '' F) ∩ D i ⊆ N

def H2 : Prop :=
  (∀ (S : Type) [TopologicalSpace S],
  let P := EuclideanSpace ℝ (Fin 2)
  let bd := fun (T : Type) [TopologicalSpace T] =>
    {x : T | ¬ ∃ U : Set T, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ Metric.ball (0 : P) 1)}
  let B := fun D : Set S => Subtype.val '' bd D
  (CompactSpace S ∧ T2Space S ∧ ∀ x : S, ∃ U : Set S, ∃ V : Set (EuclideanHalfSpace 2),
    IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ Nonempty (U ≃ₜ V)) →
  ∀ (ι : Type) [Finite ι] (N Z : Set S) (D L : ι → Set S), N.Finite → IsClosed Z →
  (∀ i, Nonempty (Metric.closedBall (0 : P) 1 ≃ₜ D i)) →
  (∀ i, ∃ a b, (∃ f : unitInterval ≃ₜ L i, (f 0).1 = a ∧ (f 1).1 = b) ∧ D i ∩ N = {a,b} ∧
    a ∈ B (D i) ∧ b ∈ B (D i) ∧ L i ⊆ D i ∧
    ((L i \ {a,b} ⊆ D i \ B (D i) ∧ D i ∩ bd S ⊆ N) ∨ L i = D i ∩ bd S)) →
  (∀ i j, i ≠ j → D i ∩ D j ⊆ N) → (∀ i, D i ∩ Z ⊆ N) →
  ∀ F : Set S, Nonempty (Circle ≃ₜ F) → F ∩ Z ⊆ N → (∀ i, F ∩ L i ⊆ N) →
  ∃ h : S ≃ₜ S, (∀ n ∈ N, h n = n) ∧ (h '' F) ∩ Z ⊆ N ∧ ∀ i, (h '' F) ∩ D i ⊆ N) →
  ∀ L : ℕ → Graph ℕ (Sym2 ℕ), (∀ i, V(L i).Finite) → (∀ i, E(L i).Finite) →
  ∃ i j, i < j ∧ ∃ (B : ℕ → Set ℕ) (f : Sym2 ℕ → Sym2 ℕ),
    let A := L i
    let D := L j
    (∀ v ∈ V(A), (B v).Nonempty) ∧
    (∀ v ∈ V(A), B v ⊆ V(D)) ∧
    (∀ e ∈ E(A), f e ∈ E(D)) ∧
    (∀ v ∈ V(A), ∀ w ∈ V(A), v ≠ w → Disjoint (B v) (B w)) ∧
    Set.InjOn f E(A) ∧
    (∀ v ∈ V(A), ∀ e ∈ E(A), A.Inc e v ↔ ∃ x ∈ B v, D.Inc (f e) x) ∧
    (∀ v ∈ V(A), ∀ e ∈ E(A), A.IsLoopAt e v ↔ ∀ x, D.Inc (f e) x → x ∈ B v) ∧
    ∀ v ∈ V(A), ∃ K ≤ D.deleteEdges (f '' E(A)), V(K) = B v ∧
      V(K).Nonempty ∧ ∀ x ∈ V(K), ∀ y ∈ V(K), Relation.ReflTransGen K.Adj x y

def H3 : Prop :=
  ∀ (A D : Graph ℕ (Sym2 ℕ)), V(A).Finite → E(A).Finite → V(D).Finite → E(D).Finite →
  ∀ (B : ℕ → Set ℕ) (f : Sym2 ℕ → Sym2 ℕ),
    ((∀ v ∈ V(A), (B v).Nonempty) ∧
    (∀ v ∈ V(A), B v ⊆ V(D)) ∧
    (∀ e ∈ E(A), f e ∈ E(D)) ∧
    (∀ v ∈ V(A), ∀ w ∈ V(A), v ≠ w → Disjoint (B v) (B w)) ∧
    Set.InjOn f E(A) ∧
    (∀ v ∈ V(A), ∀ e ∈ E(A), A.Inc e v ↔ ∃ x ∈ B v, D.Inc (f e) x) ∧
    (∀ v ∈ V(A), ∀ e ∈ E(A), A.IsLoopAt e v ↔ ∀ x, D.Inc (f e) x → x ∈ B v) ∧
    ∀ v ∈ V(A), ∃ K ≤ D.deleteEdges (f '' E(A)), V(K) = B v ∧
      V(K).Nonempty ∧ ∀ x ∈ V(K), ∀ y ∈ V(K), Relation.ReflTransGen K.Adj x y) →
    ∃ K ≤ D, ∃ C ⊆ E(K),
      let M := (K.map fun x => {y | Relation.ReflTransGen
        (fun a b => ∃ e ∈ C, K.IsLink e a b) x y}).deleteEdges C
      ∃ (v : V(A) ≃ V(M)) (e : E(A) ≃ E(M)),
        ∀ (t : E(A)) (a b : V(A)), A.IsLink t a b ↔ M.IsLink (e t) (v a) (v b)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2406_16647_R2.H1 := by
  intro htop hseq hcontract L hv he
  obtain ⟨i, j, hij, B, f, hm⟩ := hseq htop L hv he
  exact ⟨i, j, hij, hcontract (L i) (L j) (hv i) (he i) (hv j) (he j) B f hm⟩

end OMA.R_arxiv_2406_16647_R2_H1_R1
