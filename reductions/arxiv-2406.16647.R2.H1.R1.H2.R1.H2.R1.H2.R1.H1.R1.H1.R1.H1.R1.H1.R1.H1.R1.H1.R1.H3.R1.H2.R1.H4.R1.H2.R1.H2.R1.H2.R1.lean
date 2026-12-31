import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib.Data.ENat.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
theorem regularBlock (S : Type) [TopologicalSpace S] :
    let B := {x : S | ¬ ∃ U : Set S, IsOpen U ∧ x ∈ U ∧
      Nonempty (U ≃ₜ ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))}
    let d := fun s : Set S => closure s \ s
    let E := (cellsOn S).exists.choose
    let ends := fun L : Set S => {x | ∃ y : S, ∃ f : unitInterval ≃ₜ L, (f 0).1 = x ∧ (f 1).1 = y}
    let adj := fun U V : Set S => (⟨fun x y => x ≠ y ∧ x ∈ V ∧ y ∈ V ∧ ∃ e ∈ E U V, x ∈ d e ∧ y ∈ d e,
      ⟨fun _ _ ⟨h,hx,hy,e,he,hxe,hye⟩ => ⟨h.symm,hy,hx,e,he,hye,hxe⟩⟩,
      ⟨fun _ h => h.1 rfl⟩⟩ : SimpleGraph S)
    ∃ q : Set S → Set S → Prop, ∀ U V, q U V ↔
      (∀ e ∈ E U V, (d e).ncard = 2 ∧ (d e).Finite ∧ Nonempty (unitInterval ≃ₜ closure e) ∧
        ends (closure e) = d e) ∧
      (∀ e ∈ E U V, e ⊆ B ∨ Disjoint e B) ∧ V.Nonempty ∧
      ((adj U V).induce V).Preconnected ∧ ∀ v ∈ V, ((adj U V).induce (V \ {v})).Preconnected := by
  intro B d E ends adj
  exact ⟨_,fun _ _ => Iff.rfl⟩

theorem expanded (S : Type) [TopologicalSpace S] :
    let d := fun s : Set S => closure s \ s
    let E := (cellsOn S).exists.choose
    let adj := fun U V : Set S => (⟨fun x y => x ≠ y ∧ x ∈ V ∧ y ∈ V ∧ ∃ e ∈ E U V, x ∈ d e ∧ y ∈ d e,
      ⟨fun _ _ ⟨h,hx,hy,e,he,hxe,hye⟩ => ⟨h.symm,hy,hx,e,he,hye,hxe⟩⟩,
      ⟨fun _ h => h.1 rfl⟩⟩ : SimpleGraph S)
    ∃ q : Set S → Set S → Set S → Set S → (S → Set S) → (S → Set S) → (Set S → Set S) → Prop,
      ∀ U V X Y A B f, q U V X Y A B f ↔
        (∀ e ∈ E U V, f e ∈ E X Y) ∧ InjOn f (E U V) ∧
        (∀ v ∈ V, B v ⊆ Y ∧ E (A v) (B v) ⊆ E X Y) ∧ (∀ v ∈ V, (B v).Nonempty) ∧
        (∀ v ∈ V, ((adj (A v) (B v)).induce (B v)).Preconnected) ∧
        (∀ v ∈ V, ∀ w ∈ V, v ≠ w → Disjoint (B v) (B w)) ∧
        ∀ e ∈ E U V, ∀ v ∈ V, (B v ∩ d (f e)).Nonempty ↔ v ∈ d e := by
  intro d E adj
  exact ⟨_,fun _ _ _ _ _ _ _ => Iff.rfl⟩

theorem enlargedBlocks :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S],
      let P := EuclideanSpace ℝ (Fin 2)
      let d := fun s : Set S => closure s \ s
      let E := (cellsOn S).exists.choose
      let adj := fun U V : Set S => (⟨fun x y => x ≠ y ∧ x ∈ V ∧ y ∈ V ∧ ∃ e ∈ E U V, x ∈ d e ∧ y ∈ d e,
        ⟨fun _ _ ⟨h,hx,hy,e,he,hxe,hye⟩ => ⟨h.symm,hy,hx,e,he,hye,hxe⟩⟩,
        ⟨fun _ h => h.1 rfl⟩⟩ : SimpleGraph S)
      let null := fun F : Set S =>
        ∃ φ : Circle ≃ₜ F, ∃ c ∈ (univ : Set S), ∃ ψ : C(Circle × unitInterval, S),
          (∀ p, ψ p ∈ (univ : Set S)) ∧ (∀ x, ψ (x, 0) = (φ x).1) ∧ (∀ x, ψ (x, 1) = c)
      (CompactSpace S ∧ T2Space S ∧ ∀ x : S, ∃ X : Set S, ∃ Y : Set (EuclideanHalfSpace 2),
        IsOpen X ∧ IsOpen Y ∧ x ∈ X ∧ Nonempty (X ≃ₜ Y)) → ConnectedSpace S →
      {x : S | ¬ ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ Metric.ball (0 : P) 1)} = ∅ →
      ∃ k : ℕ, ∀ U V X Y : Set S, (drawingSets S).choose U V → (drawingSets S).choose X Y →
        (regularBlock S).choose U V → (regularBlock S).choose X Y →
        (k : ℕ∞) < sInf {n : ℕ∞ | ∃ F : Set S, Nonempty (Circle ≃ₜ F) ∧ F ∩ U ⊆ V ∧
          ¬ null F ∧ n = ((F ∩ V).ncard : ℕ)} →
        ∀ (A B : S → Set S) (f : Set S → Set S), (∀ v, (drawingSets S).choose (A v) (B v)) →
          (expanded S).choose U V X Y A B f → ∃ C D : S → Set S,
          (∀ v, (drawingSets S).choose (C v) (D v)) ∧ (expanded S).choose U V X Y C D f ∧
          (∀ v ∈ V, B v ⊆ D v ∧ E (A v) (B v) ⊆ E (C v) (D v)) ∧
          (⋃ v ∈ V, D v) = Y ∧ (∀ v ∈ V, ∀ e ∈ E X Y, d e ⊆ D v → e ∈ E (C v) (D v)) ∧
          ∀ r ∈ (connectedComponentIn Xᶜ) '' Xᶜ, ∀ v ∈ V,
            let R := {e ∈ E (C v) (D v) | e ⊆ closure r} ∩ E (C v) (D v)
            let W := ((D v ∩ closure r) ∩ D v) ∪ ⋃ e ∈ R, closure e ∩ D v
            ((adj (W ∪ ⋃ e ∈ R, closure e) W).induce W).Preconnected := by
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := boundaryDiscs.choose → surfaceFacts.choose → planeCriteria.choose → arcSystems.choose →
  directedBound.choose → enlargedBlocks.choose

def H2 : Prop := boundaryDiscs.choose → surfaceFacts.choose → planeCriteria.choose → arcSystems.choose →
  enlargedBlocks.choose → metricFacts.choose → connectDiscs.choose → featureCover.choose → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.paintedClaim.choose

theorem main : H1 → H2 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 :=
  fun a b e f p x g => b e f p x (a e f p x g)
end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
