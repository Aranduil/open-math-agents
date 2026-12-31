import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
theorem closureBound :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S] [ConnectedSpace S],
      let R := ↥(finiteIncidences S (Set S)).exists.choose
      let P := EuclideanSpace ℝ (Fin 2)
      let B := fun D : Set S => closure D ∩ closure (univ \ D)
      let C := fun D : Set S => Subtype.val '' {x : D | ¬ ∃ U : Set D, IsOpen U ∧
        x ∈ U ∧ Nonempty (U ≃ₜ ↥(Metric.ball (0 : P) 1))}
      ∀ (U V : Set S) (n : ℕ) (T : Set (R × R)) (L : Set S),
        (drawingSets S).choose U V → (sealedSurface S).choose →
        (respectfulRegions S).choose U V n T → (drawingSide S).choose U V n T →
        3 ≤ n → L ∈ connectedComponentIn (univ \ U) '' (univ \ U) → Nonempty (Circle ≃ₜ B L) →
        (∀ x ∈ closure L \ L, x ∈ closure (closure L)ᶜ) ∧
        Nonempty (↥(Metric.closedBall (0 : P) 1) ≃ₜ closure L) ∧ C (closure L) = B L ∧
        B (closure L) = B L ∧ closure L \ C (closure L) = L := by
  exact ⟨_,Iff.rfl⟩
theorem sewCross :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S] (α β : Type),
      let R := ↥(finiteIncidences α β).exists.choose
      let B := ↥(finiteIncidences S (Set S)).exists.choose
      let bd := fun L : Set S => closure L ∩ closure (univ \ L)
      ∀ (G : Graph α β) (U V : Set S) (K : Graph α β) (v : S → α) (e : Set S → β)
        (k n p : ℕ) (T : Set (R × R)) (W : Set (B × B))
        (X : Set S) (P : Fin p → Graph α β) (a b : Fin p → S)
        (hv : V(G).Finite) (he : E(G).Finite),
        let J := (incidenceOfGraph α β).choose G hv he
        let D := connectedComponentIn (univ \ U) '' (univ \ U)
        let C := fun L => (subChart S).choose U V (bd L)
        (sealedSurface S).choose → ConnectedSpace S → (tanglesOn α β).exists.choose J k T →
        (surfaceSpans S α β).choose G J k n T U V K v e W →
        X ∈ D → Nonempty (Circle ≃ₜ bd X) → (drawnCycles S).choose (C X).1 (C X).2 →
        3 ≤ p → p ≤ n → (List.ofFn a ++ List.ofFn b).Nodup →
        (listedOn S).choose (bd X) (List.ofFn a ++ List.ofFn b) →
        (∀ i, a i ∈ V ∩ bd X ∧ b i ∈ V ∩ bd X) →
        (∀ i, (pathBetween α β).choose G K (P i) (v (a i)) (v (b i))) →
        Pairwise (fun i j => Disjoint V(P i) V(P j)) →
        (freeVertices S (Set S)).choose V W n (range a ∪ range b) →
        (addedSpan S α β).choose G J k p T false := by
  exact ⟨_,Iff.rfl⟩
theorem extendsTangle (S : Type) [TopologicalSpace S] :
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    let E := (cellsOn S).exists.choose
    ∃ q : Set S → Set S → Set S → Set S → ℕ → Set (R × R) → Set (R × R) → Prop,
      ∀ U V U' V' n T T', q U V U' V' n T T' ↔
        ∃ H : R, H.val = (V,E U V,fun e v => e ∈ E U V ∧ v ∈ V ∧ v ∈ closure e) ∧
          ∀ A B : R, (A,B) ∈ T ↔
            (separationsOn S (Set S)).exists.choose H A B ∧ (A.val.1 ∩ B.val.1).ncard < n ∧
              ∃ p ∈ T', p.1.val.2.1 = A.val.2.1 ∩ E U' V' := by
  intro R E
  exact ⟨_,fun _ _ _ _ _ _ _ => Iff.rfl⟩

theorem circleOrder (S : Type) [TopologicalSpace S] :
    ∃ q : Set S → S → S → S → S → Prop, ∀ U a b c d, q U a b c d ↔
      ∃ φ : Circle ≃ₜ U, ∃ t₁ t₂ t₃ t₄ : ℝ, 0 ≤ t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₄ ∧ t₄ < 2 * Real.pi ∧
        (φ (Circle.exp t₁)).1 = a ∧ (φ (Circle.exp t₂)).1 = b ∧
        (φ (Circle.exp t₃)).1 = c ∧ (φ (Circle.exp t₄)).1 = d := by
  exact ⟨_,fun _ _ _ _ _ => Iff.rfl⟩

theorem drawnStrip :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S] (α β : Type),
      let R := ↥(finiteIncidences α β).exists.choose
      let B := ↥(finiteIncidences S (Set S)).exists.choose
      let bd := fun L : Set S => closure L ∩ closure (univ \ L)
      let regions := fun L : Set S => connectedComponentIn (univ \ L) '' (univ \ L)
      let C := (subChart S).choose
      let E := (cellsOn S).exists.choose
      ∀ (G : Graph α β) (U V : Set S) (K : Graph α β) (f : S → α) (e : Set S → β)
        (m n k : ℕ) (T : Set (R × R)) (W : Set (B × B)) (d : Set S → Set S → ℕ)
        (X : Set S) (v : Fin (2*k) → S) (P : Fin (k-1) → Graph α β) (i j : Fin (2*k))
        (hv : V(G).Finite) (he : E(G).Finite),
        let J := (incidenceOfGraph α β).choose G hv he
        let A := (G.induce (⋃ L ∈ range P, V(L))).restrict (⋃ L ∈ range P, E(L))
        (sealedSurface S).choose → ConnectedSpace S → (tanglesOn α β).exists.choose J m T →
        (surfaceSpans S α β).choose G J m n T U V K f e W → (tangleDistances S).choose U V n W d →
        X ∈ regions U → Nonempty (Circle ≃ₜ bd X) →
        (drawnCycles S).choose (C U V (bd X)).1 (C U V (bd X)).2 →
        3 ≤ k → (List.ofFn v).Nodup → (listedOn S).choose (bd X) (List.ofFn v) →
        (∀ l, v l ∈ V ∩ bd X) → (freeVertices S (Set S)).choose V W n (range v) →
        (∀ l : Fin (k-1), ∃ a b : Fin (2*k), a.1 = l.1 ∧ b.1 = 2*k-2-l.1 ∧
          (pathBetween α β).choose G K (P l) (f (v a)) (f (v b))) →
        Pairwise (fun a b => Disjoint V(P a) V(P b)) → i.1 = k-1 → j.1 = 2*k-1 →
        ∃ (U' V' : Set S) (K' : Graph α β) (f' : S → α) (e' : Set S → β)
          (Z : Set (B × B)) (g : Set S → Set S → ℕ) (r s : Set S),
          (surfaceSpans S α β).choose G J m n T U' V' K' f' e' Z ∧
          (tangleDistances S).choose U' V' n Z g ∧ r ∈ regions U' ∧ s ∈ regions U' ∧
          r ⊆ X ∧ s ⊆ X ∧ C U' V' (univ \ X) = (U,V) ∧ U' \ X = U ∧
          (V ⊆ V' ∧ E U V ⊆ E U' V') ∧
          (∀ x ∈ V, f' x = f x) ∧ (∀ y ∈ E U V, e' y = e y) ∧
          K' = (G.induce (V(K) ∪ V(A))).restrict (E(K) ∪ E(A)) ∧
          (extendsTangle S).choose U' V' U V n Z W ∧
          (∀ x ∈ (edgeAtoms S).choose U V, ∀ y ∈ (edgeAtoms S).choose U V, d x y ≤ g x y) ∧
          Nonempty (Circle ≃ₜ bd r) ∧ Nonempty (Circle ≃ₜ bd s) ∧
          (drawnCycles S).choose (C U' V' (bd r)).1 (C U' V' (bd r)).2 ∧
          (drawnCycles S).choose (C U' V' (bd s)).1 (C U' V' (bd s)).2 ∧
          v i ∈ bd r ∧ v j ∈ bd s ∧
          (∀ a b c h : S, a ∈ V ∩ bd X → b ∈ V ∩ bd X → c ∈ V ∩ bd X → h ∈ V ∩ bd X →
            let L := List.ofFn (fun l : Fin (k-1) => v ⟨l.1, by omega⟩) ++ [a,b,c,h] ++
              List.ofFn (fun l : Fin k => v ⟨k+l.1, by omega⟩)
            let Y := C U' V' (bd r)
            L.Nodup → (listedOn S).choose (bd X) L →
            a ∈ Y.2 ∧ b ∈ Y.2 ∧ c ∈ Y.2 ∧ h ∈ Y.2 ∧ (circleOrder S).choose Y.1 a b c h) ∧
          (∀ a b c h : S, a ∈ V ∩ bd X → b ∈ V ∩ bd X → c ∈ V ∩ bd X → h ∈ V ∩ bd X →
            let L := List.ofFn (fun l : Fin (2*k-1) => v ⟨l.1, by omega⟩) ++ [a,b,c,h]
            let Y := C U' V' (bd s)
            L.Nodup → (listedOn S).choose (bd X) L →
            a ∈ Y.2 ∧ b ∈ Y.2 ∧ c ∈ Y.2 ∧ h ∈ Y.2 ∧ (circleOrder S).choose Y.1 a b c h) ∧
          2*k-6 ≤ g r s ∧ 2*k-8 ≤ g {v i} {v j} := by
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := boundaryDiscs.choose → surfaceFacts.choose → closureBound.choose

def H2 : Prop := boundaryDiscs.choose → surfaceFacts.choose → closureBound.choose → crosscapBound.choose → sewCross.choose

def H3 : Prop := boundaryDiscs.choose → surfaceFacts.choose → metricFacts.choose → metricRestriction.choose →
  distantStrip.choose → drawnStrip.choose

def H4 : Prop := boundaryDiscs.choose → surfaceFacts.choose → metricFacts.choose → farEdge.choose →
  transactionBound.choose → uncrossed.choose → acrossRing.choose → manyRings.choose → slopeFacts.choose →
  metricRestriction.choose → excision.choose → separatedPath.choose → independentEyes.choose →
  clearedDistance.choose → remoteSide.choose → circuitsInside.choose → fieldExistence.choose →
  sewCross.choose → drawnStrip.choose → spanOrSplit.choose

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro a b c g e f m x t u i l z j k p r s h y α β ε
  exact g e f m x t u i l z j k s h y α β ε (b e f (a e f) r) (c e f m j p)

end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
