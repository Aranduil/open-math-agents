import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
theorem plainInflations (S : Type) [TopologicalSpace S] :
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
    ∃ inflate : Set S → Set S → (Set S → List S) → Set S → Set S → (Set S → List S) →
        (S → Set S) → (Set S → Set S) → Prop, ∀ U V γ W X δ f g,
      inflate U V γ W X δ f g ↔
      (∀ e ∈ cell U V, g e ∈ cell W X) ∧ (∀ e ∈ cell U V, (d (g e)).ncard = (d e).ncard) ∧
      InjOn g (cell U V) ∧ (∀ v ∈ V, (f v).Nonempty) ∧ (∀ v ∈ V, f v ⊆ X) ∧
      (∀ v ∈ V, ((sk W X).induce (f v)).Preconnected) ∧
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → Disjoint (f v) (f w)) ∧
      (∀ e ∈ cell U V, ∀ (i : ℕ) (hi : i < (γ e).length) (hj : i < (δ (g e)).length),
         (δ (g e))[i] ∈ f (γ e)[i]) := by
  intro P F cuffs d cell sk
  exact ⟨_,fun _ _ _ _ _ _ _ _ => Iff.rfl⟩

theorem fitting (S : Type) [TopologicalSpace S] :
    let F := {x : S | ¬ ∃ A : Set S, IsOpen A ∧ x ∈ A ∧
      Nonempty (A ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)}
    let E := (cellsOn S).exists.choose
    ∃ q : Set S → (Set S → List S) → (Set S → Prop) → Set S → Set S → (Set S → List S) → Prop,
      ∀ A δ l U V γ, q A δ l U V γ ↔
      A ⊆ V ∧ {s ∈ E F A | ¬ l s} ⊆ E U V ∧
      (∀ e ∈ E U V, (e ∩ F).Nonempty → ∀ s ∈ E F A, e ⊆ s →
        ∃ (f : unitInterval ≃ₜ closure s) (a b : unitInterval), a < b ∧ e ⊆ s ∧
        (δ s).head? = some (f 0).1 ∧ (δ s).getLast? = some (f 1).1 ∧
        (γ e).head? = some (f a).1 ∧ (γ e).getLast? = some (f b).1) ∧
      ∀ e ∈ E U V, (closure e \ e).ncard = 3 → ∀ r ∈ (connectedComponentIn Uᶜ) '' Uᶜ,
        3 ≤ (closure r ∩ V).ncard → ∀ f ∈ (connectedComponentIn (e ∩ closure r)) '' (e ∩ closure r),
          (closure f ∩ F).Nonempty := by
  intro F E
  exact ⟨_,fun _ _ _ _ _ _ => Iff.rfl⟩

theorem filledCuffs (S T : Type) [TopologicalSpace S] [TopologicalSpace T] :
    let P := EuclideanSpace ℝ (Fin 2)
    let F := fun (Y : Type) [TopologicalSpace Y] =>
      {x : Y | ¬ ∃ A : Set Y, IsOpen A ∧ x ∈ A ∧ Nonempty (A ≃ₜ Metric.ball (0 : P) 1)}
    let C := (connectedComponentIn (F S)) '' F S
    ∃ q : (S → T) → (Set S → Set T) → Prop, ∀ j D, q j D ↔
      (CompactSpace T ∧ T2Space T ∧ ∀ x : T, ∃ X : Set T, ∃ Y : Set (EuclideanHalfSpace 2),
        IsOpen X ∧ IsOpen Y ∧ x ∈ X ∧ Nonempty (X ≃ₜ Y)) ∧ ConnectedSpace T ∧ F T = ∅ ∧ IsEmbedding j ∧
      (∀ c ∈ C, Nonempty (Metric.closedBall (0 : P) 1 ≃ₜ closure (D c))) ∧
      (∀ c ∈ C, Subtype.val '' F (closure (D c)) = j '' c) ∧
      (∀ c ∈ C, ∀ d ∈ C, c ≠ d → Disjoint (closure (D c)) (closure (D d))) ∧
      (range j)ᶜ = ⋃ c ∈ C, D c := by
  intro P F C
  exact ⟨_,fun _ _ => Iff.rfl⟩

theorem radialGrid (S : Type) [TopologicalSpace S] :
    let E := (cellsOn S).exists.choose
    ∃ q : Set S → Set S → Set S → Set S → Prop, ∀ U V X Y, q U V X Y ↔
      (drawingSets S).choose X Y ∧ (preRadial S).choose U V X Y ∧
      ∀ A B : Set S, (drawingSets S).choose A B → (preRadial S).choose U V A B →
        (Y ⊆ B ∧ E X Y ⊆ E A B) → (B ⊆ Y ∧ E A B ⊆ E X Y) := by
  intro E
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

theorem radialOrder (S : Type) [TopologicalSpace S] :
    let E := (cellsOn S).exists.choose
    let null := fun F : Set S =>
      ∃ φ : Circle ≃ₜ F, ∃ c ∈ (univ : Set S), ∃ ψ : C(Circle × unitInterval, S),
        (∀ p, ψ p ∈ (univ : Set S)) ∧ (∀ x, ψ (x, 0) = (φ x).1) ∧ (∀ x, ψ (x, 1) = c)
    ∃ q : Set S → Set S → ℕ∞, ∀ U V, q U V = sInf {n : ℕ∞ | ∃ X Y : Set S,
      (drawingSets S).choose X Y ∧ ((Y ⊆ V ∧ E X Y ⊆ E U V) ∧ (drawnCycles S).choose X Y) ∧
      ¬ null X ∧ n = ((E X Y).ncard / 2 : ℕ)} := by
  intro E null
  exact ⟨_,fun _ _ => rfl⟩

theorem frameRespect (S : Type) [TopologicalSpace S] :
    let F := {x : S | ¬ ∃ A : Set S, IsOpen A ∧ x ∈ A ∧
      Nonempty (A ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)}
    let E := (cellsOn S).exists.choose
    ∃ q : Set S → Set S → Set S → (Set S → Set S) → Prop, ∀ A U V g, q A U V g ↔
      ∀ e ∈ E U V, (e ∩ F).Nonempty → (g e ∩ F).Nonempty ∧
        ∀ s ∈ E F A, e ⊆ s ↔ g e ⊆ s := by
  intro F E
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

theorem turnLinear :
    ∃ q : Prop, q ↔ ∀ (S T : Type) [TopologicalSpace S] [T2Space S] [TopologicalSpace T] [T2Space T]
      (j : S → T) (D : Set S → Set T), (filledCuffs S T).choose j D →
      (CompactSpace S ∧ T2Space S ∧ ∀ x : S, ∃ X : Set S, ∃ Y : Set (EuclideanHalfSpace 2),
        IsOpen X ∧ IsOpen Y ∧ x ∈ X ∧ Nonempty (X ≃ₜ Y)) →
      ∃ n : ℕ, ∀ A δ l U V γ W X μ M N,
        (markedFrame S).choose A δ l →
        (admissiblePainting S).exists.choose U V γ → (admissiblePainting S).exists.choose W X μ →
        (radialGrid T).choose (j '' U) (j '' V) M N →
        (fitting S).choose A δ l U V γ → (fitting S).choose A δ l W X μ →
        (n : ℕ∞) ≤ (radialOrder T).choose M N →
        ∀ f g, (plainInflations S).choose U V γ W X μ f g → (frameRespect S).choose A U V g →
          ∃ f', (linearInflations S).exists.choose U V γ W X μ f' g ∧ ∀ v ∈ V, f v ⊆ f' v := by
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := boundaryDiscs.choose → surfaceFacts.choose → arcSystems.choose →
  enlargedBlocks.choose → turnLinear.choose

def H2 : Prop := boundaryDiscs.choose → surfaceFacts.choose → planeCriteria.choose → arcSystems.choose →
  turnLinear.choose → metricFacts.choose → connectDiscs.choose → featureCover.choose → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.paintedClaim.choose

theorem main : H1 → H2 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun a b e f p x g => b e f p x (a e f x g)
end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
