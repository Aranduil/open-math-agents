import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
theorem addedSpan (S α β : Type) [TopologicalSpace S] :
    let R := ↥(finiteIncidences α β).exists.choose
    ∃ q : Graph α β → R → ℕ → ℕ → Set (R × R) → Bool → Prop, ∀ G J k n T t, q G J k n T t ↔
      ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y),
        (sealedSurface Y).choose ∧ ConnectedSpace Y ∧ (newHandle S Y).choose t ∧
        ∃ (U V : Set Y) (K : Graph α β) (v : Y → α) (e : Set Y → β)
          (W : Set (↥(finiteIncidences Y (Set Y)).exists.choose × ↥(finiteIncidences Y (Set Y)).exists.choose)),
          (surfaceSpans Y α β).choose G J k n T U V K v e W := by
  exact ⟨_,fun _ _ _ _ _ _ => Iff.rfl⟩

theorem sewHandle :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S] (α β : Type),
      let R := ↥(finiteIncidences α β).exists.choose
      let B := ↥(finiteIncidences S (Set S)).exists.choose
      let bd := fun L : Set S => closure L ∩ closure (univ \ L)
      ∀ (G : Graph α β) (U V : Set S) (K : Graph α β) (v : S → α) (e : Set S → β)
        (k n p : ℕ) (T : Set (R × R)) (W : Set (B × B))
        (X Y : Set S) (P : Fin p → Graph α β) (a b : Fin p → S)
        (hv : V(G).Finite) (he : E(G).Finite),
        let J := (incidenceOfGraph α β).choose G hv he
        let D := connectedComponentIn (univ \ U) '' (univ \ U)
        let C := fun L => (subChart S).choose U V (bd L)
        (sealedSurface S).choose → ConnectedSpace S → (tanglesOn α β).exists.choose J k T →
        (surfaceSpans S α β).choose G J k n T U V K v e W →
        X ∈ D → Y ∈ D → X ≠ Y → Nonempty (Circle ≃ₜ bd X) → Nonempty (Circle ≃ₜ bd Y) →
        (drawnCycles S).choose (C X).1 (C X).2 → (drawnCycles S).choose (C Y).1 (C Y).2 →
        (∀ r ∈ D, (closure r ∩ (V ∩ bd X)).Nonempty → Disjoint (closure r) (V ∩ bd Y)) →
        (∀ F : Set S, Nonempty (unitInterval ≃ₜ F) → F ∩ U ⊆ V → F ⊆ univ \ (X ∪ Y) →
          (F ∩ bd X).Nonempty → (F ∩ bd Y).Nonempty → p ≤ (F ∩ V).ncard) →
        3 ≤ p → p ≤ n → (List.ofFn a).Nodup → (List.ofFn b).Nodup →
        (listedOn S).choose (bd X) (List.ofFn a) → (listedOn S).choose (bd Y) (List.ofFn b) →
        (∀ i, a i ∈ V ∩ bd X ∧ b i ∈ V ∩ bd Y) →
        (∀ i, (pathBetween α β).choose G K (P i) (v (a i)) (v (b i))) →
        Pairwise (fun i j => Disjoint V(P i) V(P j)) →
        (freeVertices S (Set S)).choose V W n (range a) → (freeVertices S (Set S)).choose V W n (range b) →
        (addedSpan S α β).choose G J k p T true := by
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := boundaryDiscs.choose → surfaceFacts.choose → handleBound.choose → sewHandle.choose

def H2 : Prop := boundaryDiscs.choose → surfaceFacts.choose → metricFacts.choose → slopeFacts.choose →
  metricRestriction.choose → excision.choose → separatedPath.choose → clearedDistance.choose →
  remoteSide.choose → circuitsInside.choose → broadZone.choose → fieldExistence.choose → sewHandle.choose → addHair.choose

def H3 : Prop := boundaryDiscs.choose → surfaceFacts.choose → metricFacts.choose → farEdge.choose →
  transactionBound.choose → uncrossed.choose → acrossRing.choose → manyRings.choose → slopeFacts.choose →
  metricRestriction.choose → excision.choose → distantStrip.choose → crosscapBound.choose →
  separatedPath.choose → independentEyes.choose → clearedDistance.choose → remoteSide.choose → circuitsInside.choose →
  fieldExistence.choose → spanOrSplit.choose

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro a b c e f m d x w t u i l z j k p q r s h y α β γ δ ε
  exact ⟨b e f m z j k s y α β γ ε (a e f q),c e f m x t u i l z j k p r s h y α β ε⟩

end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
