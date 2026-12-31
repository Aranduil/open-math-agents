import OMAReductions.R_arxiv_2406_16647_R2_H1_R1
import Mathlib.Topology.Compactification.OnePoint.Basic

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1

open Set Topology unitInterval Graph

theorem cellsOn (S : Type) [TopologicalSpace S] :
    ∃! cells : Set S → Set S → Set (Set S), ∀ U V C,
      C ∈ cells U V ↔ C.Nonempty ∧ C ⊆ U \ V ∧ IsPathConnected C ∧
        ∀ D : Set S, D ⊆ U \ V → IsPathConnected D → C ⊆ D → D = C := by
  refine ⟨fun U V => {C | C.Nonempty ∧ C ⊆ U \ V ∧ IsPathConnected C ∧
    ∀ D : Set S, D ⊆ U \ V → IsPathConnected D → C ⊆ D → D = C}, fun _ _ _ => Iff.rfl, ?_⟩
  intro cells h
  funext U V
  exact Set.ext (h U V)

theorem admissiblePainting (S : Type) [TopologicalSpace S] :
    let P := EuclideanSpace ℝ (Fin 2)
    let F := fun (T : Type) [TopologicalSpace T] =>
      {x : T | ¬ ∃ A : Set T, IsOpen A ∧ x ∈ A ∧ Nonempty (A ≃ₜ Metric.ball (0 : P) 1)}
    let B := fun A : Set S => Subtype.val '' F A
    let d := fun A : Set S => closure A \ A
    let cell := (cellsOn S).exists.choose
    let closed := fun A : Set S => Nonempty (Metric.closedBall (0 : P) 1 ≃ₜ A)
    let ends := fun L : Set S => {x | ∃ y : S, ∃ f : unitInterval ≃ₜ L, (f 0).1 = x ∧ (f 1).1 = y}
    ∃! paint : Set S → Set S → (Set S → List S) → Prop, ∀ U V γ,
      paint U V γ ↔ IsClosed U ∧ V ⊆ U ∧ V.Finite ∧ F S ⊆ U ∧ (cell U V).Finite ∧
        (∀ e ∈ cell U V,
          ((d e).ncard = 2 ∧ (d e).Finite ∧ Nonempty (unitInterval ≃ₜ closure e) ∧
            ends (closure e) = d e) ∨
          ((d e).ncard = 3 ∧ (d e).Finite ∧ closed (closure e) ∧ d e ⊆ B (closure e))) ∧
        (∀ e ∈ cell U V, (γ e).Nodup) ∧
        (∀ e ∈ cell U V, {v | v ∈ γ e} = d e) ∧
        (∀ e ∈ cell U V, (e ∩ F S).Nonempty → (d e).ncard = 2 ∧ e ⊆ F S) ∧
        (cell U V).Nonempty ∧
        ∀ L : Set S, Nonempty (Circle ≃ₜ L) → L ∩ U ⊆ V → (L ∩ F S).Finite →
          (L ∩ V).ncard + (L ∩ F S).ncard ≤ 2 → ∃ D : Set S, closed D ∧ B D = L ∧ D ∩ V ⊆ L := by
  intro P F B d cell closed ends
  refine ⟨_, fun _ _ _ => Iff.rfl, ?_⟩
  intro p h
  funext U V γ
  exact propext (h U V γ)

theorem linearInflations (S : Type) [TopologicalSpace S] :
    let P := EuclideanSpace ℝ (Fin 2)
    let F := {x : S | ¬ ∃ A : Set S, IsOpen A ∧ x ∈ A ∧ Nonempty (A ≃ₜ Metric.ball (0 : P) 1)}
    let cuffs := (connectedComponentIn F) '' F
    let d := fun A : Set S => closure A \ A
    let cell := (cellsOn S).exists.choose
    let sk := fun U V : Set S => ({
        Adj := fun x y =>
          x ≠ y ∧ x ∈ V ∧ y ∈ V ∧ ∃ e ∈ cell U V, x ∈ d e ∧ y ∈ d e
        symm := ⟨fun _ _ ⟨h, hx, hy, e, he, hxe, hye⟩ => ⟨h.symm, hy, hx, e, he, hye, hxe⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ } : SimpleGraph S)
    let before := fun {Θ : Set S} (f : Circle ≃ₜ Θ) (x : S) (A : Set S) =>
      let atTime := fun t : ℝ => (f (Circle.exp t)).1
      ∃ a b : ℝ, a < b ∧ b ≤ a + 2 * Real.pi ∧ atTime a = x ∧ A = atTime '' Ioo a b
    ∃! inflate : Set S → Set S → (Set S → List S) → Set S → Set S → (Set S → List S) →
        (S → Set S) → (Set S → Set S) → Prop, ∀ U V γ W X δ f g,
      inflate U V γ W X δ f g ↔
      (∀ e ∈ cell U V, g e ∈ cell W X) ∧ (∀ e ∈ cell U V, (d (g e)).ncard = (d e).ncard) ∧
      InjOn g (cell U V) ∧ (∀ v ∈ V, (f v).Nonempty) ∧ (∀ v ∈ V, f v ⊆ X) ∧
      (∀ v ∈ V, ((sk W X).induce (f v)).Preconnected) ∧
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → Disjoint (f v) (f w)) ∧
      (∀ e ∈ cell U V, ∀ (i : ℕ) (hi : i < (γ e).length) (hj : i < (δ (g e)).length),
         (δ (g e))[i] ∈ f (γ e)[i]) ∧
      (∀ e ∈ cell U V, ∀ Θ ∈ cuffs, (e ∩ Θ).Nonempty ↔ (g e ∩ Θ).Nonempty) ∧
      (∀ a ∈ cell W X, (a ∩ F).Nonempty → a ∉ g '' cell U V → ∃ v ∈ V, d a ⊆ f v) ∧
      ∀ e ∈ cell U V, ∀ Θ ∈ cuffs, (e ∩ Θ).Nonempty → ∀ l : Circle ≃ₜ Θ,
        ∀ n m, (γ e).head? = some n → (δ (g e)).head? = some m →
          before l n e → before l m (g e) := by
  intro P F cuffs d cell sk before
  refine ⟨_, fun _ _ _ _ _ _ _ _ => Iff.rfl, ?_⟩
  intro p h
  funext U V γ W X δ f g
  exact propext (h U V γ W X δ f g)

open unitInterval
theorem boundaryBase :
    ∃ p : Prop, p ↔
  ∀ (S : Type) [TopologicalSpace S] (Z F : Set S),
  let P := EuclideanSpace ℝ (Fin 2)
  let B := fun (T : Type) [TopologicalSpace T] =>
    {x : T | ¬ ∃ A : Set T, IsOpen A ∧ x ∈ A ∧ Nonempty (A ≃ₜ Metric.ball (0 : P) 1)}
  let closed := fun D : Set S => Nonempty (Metric.closedBall (0 : P) 1 ≃ₜ D)
  let bd := fun D : Set S => Subtype.val '' (B D)
  let N := ∃ φ : Circle ≃ₜ F, ∃ c ∈ Z, ∃ ψ : C(Circle × unitInterval, S),
    (∀ p, ψ p ∈ Z) ∧ (∀ x, ψ (x, 0) = (φ x).1) ∧ (∀ x, ψ (x, 1) = c)
  (CompactSpace S ∧ T2Space S ∧ ∀ x : S, ∃ A : Set S, ∃ D : Set (EuclideanHalfSpace 2),
    IsOpen A ∧ IsOpen D ∧ x ∈ A ∧ Nonempty (A ≃ₜ D)) → ConnectedSpace S →
    Nonempty (Circle ≃ₜ F) → F ⊆ Z → Disjoint F (B S) →
    (N → ∃ D : Set S, D ⊆ Z ∧ closed D ∧ bd D = F) ∧
    ((∃ D : Set S, D ⊆ Z ∧ closed D ∧ F ⊆ D) → N) ∧
    (∀ D E : Set S, closed D → closed E → bd D = F → bd E = F → ¬ Nonempty (S ≃ₜ OnePoint P) → D = E) := by
  exact ⟨_,Iff.rfl⟩

theorem paintedClaim : ∃ q : Prop, q ↔
  ∀ (S : Type) [TopologicalSpace S] {Ω : Type} [Preorder Ω],
  (CompactSpace S ∧ T2Space S ∧ ∀ x : S, ∃ A : Set S, ∃ B : Set (EuclideanHalfSpace 2),
    IsOpen A ∧ IsOpen B ∧ x ∈ A ∧ Nonempty (A ≃ₜ B)) →
  ConnectedSpace S → WellQuasiOrderedLE Ω →
  ∀ (U V : ℕ → Set S) (γ : ℕ → Set S → List S) (φ : ℕ → Set S → Ω),
    (∀ i, (admissiblePainting S).exists.choose (U i) (V i) (γ i)) →
    ∃ i j, i < j ∧ ∃ (f : S → Set S) (g : Set S → Set S),
      (linearInflations S).exists.choose (U i) (V i) (γ i) (U j) (V j) (γ j) f g ∧
        ∀ e ∈ (cellsOn S).exists.choose (U i) (V i), φ i e ≤ φ j (g e) := by
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := boundaryBase.choose

def H2 : Prop :=
  boundaryBase.choose →
 (∀ (S:Type) [TopologicalSpace S],
 let P:=EuclideanSpace ℝ (Fin 2)
 let bd:=fun (T:Type) [TopologicalSpace T] =>
 {x:T | ¬ ∃ U:Set T,IsOpen U∧x∈U∧Nonempty (U ≃ₜ Metric.ball (0:P) 1)}
 let B:=fun D:Set S =>Subtype.val '' bd D
 (CompactSpace S∧T2Space S∧∀ x:S,∃ U:Set S,∃ V:Set (EuclideanHalfSpace 2),
 IsOpen U∧IsOpen V∧x∈U∧Nonempty (U ≃ₜ V))→
 ∀ (ι:Type) [Finite ι] (N Z:Set S) (D L:ι→Set S),N.Finite→IsClosed Z→
 (∀ i,Nonempty (Metric.closedBall (0:P) 1 ≃ₜ D i))→
 (∀ i,∃ a b,(∃ f:unitInterval ≃ₜ L i,(f 0).1 = a∧(f 1).1 = b)∧D i∩N = {a,b}∧
 a∈B (D i)∧b∈B (D i)∧L i⊆D i∧
 ((L i \ {a,b}⊆D i \ B (D i)∧D i∩bd S⊆N) ∨ L i = D i∩bd S))→
 (∀ i j,i ≠ j→D i∩D j⊆N)→(∀ i,D i∩Z⊆N)→
 ∀ F:Set S,Nonempty (Circle ≃ₜ F)→F∩Z⊆N→(∀ i,F∩L i⊆N)→
 ∃ h:S ≃ₜ S,(∀ n∈N,h n = n)∧(h '' F)∩Z⊆N∧∀ i,(h '' F)∩D i⊆N)→
 ∀ L:ℕ→Graph ℕ (Sym2 ℕ),(∀ i,V(L i).Finite)→(∀ i,E(L i).Finite)→
 ∃ i j,i < j∧∃ (B:ℕ→Set ℕ) (f:Sym2 ℕ→Sym2 ℕ),
 let A:=L i
 let D:=L j
 (∀ v∈V(A),(B v).Nonempty)∧
 (∀ v∈V(A),B v⊆V(D))∧
 (∀ e∈E(A),f e∈E(D))∧
 (∀ v∈V(A),∀ w∈V(A),v ≠ w→Disjoint (B v) (B w))∧
 Set.InjOn f E(A)∧
 (∀ v∈V(A),∀ e∈E(A),A.Inc e v↔∃ x∈B v,D.Inc (f e) x)∧
 (∀ v∈V(A),∀ e∈E(A),A.IsLoopAt e v↔∀ x,D.Inc (f e) x→x∈B v)∧
 ∀ v∈V(A),∃ K≤D.deleteEdges (f '' E(A)),V(K) = B v∧
 V(K).Nonempty∧∀ x∈V(K),∀ y∈V(K),Relation.ReflTransGen K.Adj x y

theorem main : H1 → H2 → OMA.R_arxiv_2406_16647_R2_H1_R1.H2 := by
  intro hw rest
  exact rest hw

end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
