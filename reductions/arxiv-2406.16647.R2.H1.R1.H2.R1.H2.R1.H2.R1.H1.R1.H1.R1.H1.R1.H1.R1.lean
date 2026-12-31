import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Adapted from GraphMinor 89c19b2f, M. Hajiaghayi & M. JafariRaviz, Apache-2.0.
theorem drawingSets (S : Type) [TopologicalSpace S] :
    let ed := (cellsOn S).exists.choose
    ∃ p : Set S → Set S → Prop, ∀ U V, p U V ↔
      V ⊆ U ∧ IsClosed U ∧ V.Finite ∧ (ed U V).Finite ∧
      ∀ e ∈ ed U V,
        (∃ u v : S, u ≠ v ∧ closure e ∩ V = {u,v} ∧
          ∃ f : unitInterval ≃ₜ ↥(closure e), (f 0).1 = u ∧ (f 1).1 = v) ∨
        (∃ u : S, closure e ∩ V = {u} ∧ Nonempty (Circle ≃ₜ ↥(closure e))) := by
  intro ed
  exact ⟨_,fun _ _ => Iff.rfl⟩

theorem linesInRegion (S : Type) [TopologicalSpace S] :
    let ed := (cellsOn S).exists.choose
    ∃ p : Set S → Set S → Set S → S → S → Prop, ∀ U V D u v, p U V D u v ↔
      let L := {e | e ∈ ed U V ∧ e ⊆ D} ∩ ed U V
      let A := (V ∩ D ∩ V) ∪ ⋃ e ∈ L, closure e ∩ V
      let B := A ∪ ⋃ e ∈ L, closure e
      ∃ K : Graph S (Set S), V(K) = A ∧ E(K) = ed B A ∧
        (∀ e x y, K.IsLink e x y ↔ e ∈ ed B A ∧ x ∈ A ∧ y ∈ A ∧ closure e ∩ A = {x,y}) ∧
        (graphTrails S (Set S)).choose K K u v := by
  intro ed
  exact ⟨_,fun _ _ _ _ _ => Iff.rfl⟩

theorem rigidRegions (S : Type) [TopologicalSpace S] :
    let C := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    ∃ p : Set S → Set S → Prop, ∀ U V, p U V ↔
      ∀ F : Set S, Nonempty (Circle ≃ₜ F) → F ∩ U ⊆ V → (F ∩ V).ncard ≤ 2 →
        ∃ D : Set S, Nonempty (C ≃ₜ D) ∧ closure D ∩ closure (univ \ D) = F ∧
          (D ∩ U ⊆ F ∨ ∃ u v : S, u ≠ v ∧ F ∩ V = {u,v} ∧
            (linesInRegion S).choose U V D u v) := by
  intro C
  exact ⟨_,fun _ _ => Iff.rfl⟩

theorem respectfulRegions (S : Type) [TopologicalSpace S] :
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    let ed := (cellsOn S).exists.choose
    let P := EuclideanSpace ℝ (Fin 2)
    ∃ q : Set S → Set S → ℕ → Set (R × R) → Prop, ∀ U V k T, q U V k T ↔
      let trim := fun (D : Set S) =>
        (V ∩ D,{e | e ∈ ed U V ∧ e ⊆ D},
          fun (e : Set S) (x : S) => (e ∈ ed U V ∧ x ∈ V ∧ x ∈ closure e) ∧ e ⊆ D ∧ x ∈ D)
      (ConnectedSpace S ∧ ∀ r ∈ (connectedComponentIn (univ \ U)) '' (univ \ U),
        IsOpen r ∧ Nonempty (↥(Metric.ball (0 : P) 1) ≃ₜ r)) ∧
      ConnectedSpace S ∧
      ∀ F : Set S, Nonempty (Circle ≃ₜ F) → F ∩ U ⊆ V → (F ∩ V).ncard < k →
        ∃ D : Set S, Nonempty (↥(Metric.closedBall (0 : P) 1) ≃ₜ D) ∧
          closure D ∩ closure (univ \ D) = F ∧
          ∃ A B : R, A.1 = trim D ∧ B.1 = trim (closure (univ \ D)) ∧ (A,B) ∈ T := by
  intro R ed P
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

theorem restrictedSides (S α β : Type) :
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    let D := ↥(finiteIncidences α β).exists.choose
    ∃ q : D → R → Graph α β → (S → α) → (Set S → β) → ℕ → Set (D × D) → Set (R × R) → Prop,
      ∀ G H K v e θ T W, q G H K v e θ T W ↔
        ∀ A B : D, (separationsOn α β).exists.choose G A B → (A.1.1 ∩ B.1.1).ncard < θ →
          ∀ L M : R, ((separationsOn S (Set S)).exists.choose H L M ∧
            v '' L.1.1 = A.1.1 ∩ V(K) ∧ e '' L.1.2.1 = A.1.2.1 ∩ E(K) ∧
            v '' M.1.1 = B.1.1 ∩ V(K) ∧ e '' M.1.2.1 = B.1.2.1 ∩ E(K)) →
            ((A,B) ∈ T ↔ (L,M) ∈ W) := by
  intro R D
  exact ⟨_,fun _ _ _ _ _ _ _ _ => Iff.rfl⟩

theorem surfaceSpans (S α β : Type) [TopologicalSpace S] :
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    let D := ↥(finiteIncidences α β).exists.choose
    let ed := (cellsOn S).exists.choose
    ∃ q : Graph α β → D → ℕ → ℕ → Set (D × D) → Set S → Set S →
      Graph α β → (S → α) → (Set S → β) → Set (R × R) → Prop,
      ∀ G J k n T U V K v e W, q G J k n T U V K v e W ↔
        (drawingSets S).choose U V ∧ K ≤ G ∧ BijOn v V V(K) ∧ BijOn e (ed U V) E(K) ∧
        (∀ a ∈ ed U V, ∀ x ∈ V, K.Inc (e a) (v x) ↔ x ∈ closure a) ∧
        (rigidRegions S).choose U V ∧ (respectfulRegions S).choose U V n W ∧
        n ≤ k ∧ ∃ H : R, H.val = (V,ed U V,fun a x => a ∈ ed U V ∧ x ∈ V ∧ x ∈ closure a) ∧
          (tanglesOn S (Set S)).exists.choose H n W ∧
          (restrictedSides S α β).choose J H K v e n T W := by
  intro R D ed
  exact ⟨_,fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl⟩

theorem sealedSurface (S : Type) [TopologicalSpace S] :
    ∃ p : Prop, p ↔ CompactSpace S ∧ T2Space S ∧ ∀ x : S, ∃ U : Set S,
      IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  exact ⟨_,Iff.rfl⟩

theorem newHandle (S S' : Type) [TopologicalSpace S] [TopologicalSpace S'] :
    let P := EuclideanSpace ℝ (Fin 2)
    let bd := fun (X : Type) [TopologicalSpace X] => {x : X | ¬ ∃ U : Set X, IsOpen U ∧
      x ∈ U ∧ Nonempty (U ≃ₜ ↥(Metric.ball (0 : P) 1))}
    let IsSurface := fun (X : Type) [TopologicalSpace X] => CompactSpace X ∧ T2Space X ∧
      ∀ x : X, ∃ (U : Set X) (V : Set (EuclideanHalfSpace 2)),
        IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ Nonempty (U ≃ₜ V)
    let disc := fun Δ : Set S => IsOpen Δ ∧ Nonempty (↥(Metric.ball (0 : P) 1) ≃ₜ Δ)
    let M := Quotient (Relation.EqvGen.setoid (fun p q : unitInterval × unitInterval =>
      p.1 = 0 ∧ q.1 = 1 ∧ q.2 = unitInterval.symm p.2))
    let C := Set.Icc (1 : ℝ) 2 ×ˢ (univ : Set Circle)
    ∃ q : Bool → Prop, ∀ b, q b ↔
      IsSurface S ∧ IsSurface S' ∧ bd S' = ∅ ∧
      if b then
        ∃ (A B : Set S) (X Y : Set S'), disc A ∧ disc B ∧ Disjoint (closure A) (closure B) ∧
          Disjoint (closure A) (bd S) ∧ Disjoint (closure B) (bd S) ∧
          X ∪ Y = univ ∧ X ∩ Y = (↑) '' bd X ∧ X ∩ Y = (↑) '' bd Y ∧
          Nonempty (↥((univ : Set S) \ (A ∪ B)) ≃ₜ X) ∧ Nonempty (C ≃ₜ Y)
      else
        ∃ (A : Set S) (X Y : Set S'), disc A ∧ Disjoint (closure A) (bd S) ∧
          X ∪ Y = univ ∧ X ∩ Y = (↑) '' bd X ∧ X ∩ Y = (↑) '' bd Y ∧
          Nonempty (↥((univ : Set S) \ A) ≃ₜ X) ∧ Nonempty (M ≃ₜ Y) := by
  intro P bd IsSurface disc M C
  exact ⟨_,fun _ => Iff.rfl⟩

theorem largeSpan (S α β : Type) [TopologicalSpace S] :
    let D := ↥(finiteIncidences α β).exists.choose
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    ∃ q : Graph α β → D → Set (D × D) → ℕ → ℕ → Prop,
      ∀ G H T k l, q G H T k l ↔
      ∃ (n : ℕ) (U V : Set S) (K : Graph α β) (v : S → α) (e : Set S → β) (W : Set (R × R)),
        l ≤ n ∧ (surfaceSpans S α β).choose G H k n T U V K v e W := by
  intro D R
  exact ⟨_,fun _ _ _ _ _ => Iff.rfl⟩

theorem allLinks (n : ℕ) :
    ∃ K : Graph (Fin n) (Sym2 (Fin n)), V(K) = univ ∧
      ∀ e x y, K.IsLink e x y ↔ x ≠ y ∧ e = s(x,y) := by
  let K : Graph (Fin n) (Sym2 (Fin n)) := {
    vertexSet := univ
    edgeSet := {e | ∃ x y, x ≠ y ∧ e = s(x,y)}
    IsLink e x y := x ≠ y ∧ e = s(x,y)
    isLink_symm _ _ := ⟨fun _ _ ⟨hne,he⟩ => ⟨hne.symm,he.trans Sym2.eq_swap⟩⟩
    eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
      have heq : s(_, _) = s(_, _) := h1.2.symm.trans h2.2
      rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    edge_mem_iff_exists_isLink _ := Iff.rfl
    left_mem_of_isLink _ _ _ _ := Set.mem_univ _ }
  exact ⟨K,rfl,fun _ _ _ => Iff.rfl⟩

theorem spanAlternatives :
    ∃ p : Prop, p ↔
      ∀ (S : Type) [TopologicalSpace S] [T2Space S], (sealedSurface S).choose → ConnectedSpace S →
      ∀ a b : ℕ, 1 ≤ b → ∃ k r z l : ℕ, 1 ≤ l ∧ ∀ α β : Type,
        let D := ↥(finiteSocieties α β).choose
        let R := ↥(finiteIncidences α β).exists.choose
        ∀ (G : Graph α β) (n : ℕ) (T : Set (R × R)) (hv : V(G).Finite) (he : E(G).Finite),
          let H := (incidenceOfGraph α β).choose G hv he
          (tanglesOn α β).exists.choose H n T → (largeSpan S α β).choose G H T n l →
          (∃ (S' : Type) (_ : TopologicalSpace S') (_ : T2Space S'),
            (sealedSurface S').choose ∧ ConnectedSpace S' ∧
            ((newHandle S S').choose true ∨ (newHandle S S').choose false) ∧
            (largeSpan S' α β).choose G H T n b) ∨
          (∃ (Z : Set α) (U : Set D) (d : D → Set S) (p : α → S),
            Z ⊆ V(G) ∧ Z.ncard ≤ z ∧ Z.ncard < n ∧
            (dividedBy α β).choose (G.induce (V(G) \ Z)) ((deleteTangles α β).choose H T Z n) U ∧
            (restrictedType α β).choose (G.induce (V(G) \ Z)) r k U ∧
            (discArrangement α β S).choose U d p) ∨
          (controlledGraph α β (Fin a) (Sym2 (Fin a))).choose G (allLinks a).choose T := by
  exact ⟨_,Iff.rfl⟩

theorem sphereSpans :
    ∃ p : Prop, p ↔ ∀ l : ℕ, 1 ≤ l → ∃ m : ℕ, 1 ≤ m ∧ ∀ α β : Type,
      let R := ↥(finiteIncidences α β).exists.choose
      ∀ (G : Graph α β) (n : ℕ) (T : Set (R × R)) (hv : V(G).Finite) (he : E(G).Finite),
        let H := (incidenceOfGraph α β).choose G hv he
        (tanglesOn α β).exists.choose H n T → m ≤ n →
        ∀ (S : Type) [TopologicalSpace S] [T2Space S], (sealedSurface S).choose → ConnectedSpace S →
          Nonempty (S ≃ₜ OnePoint (EuclideanSpace ℝ (Fin 2))) →
          (largeSpan S α β).choose G H T n l := by
  exact ⟨_,Iff.rfl⟩

theorem spanForces :
    ∃ p : Prop, p ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S] (γ δ : Type) (L : Graph γ δ),
      (sealedSurface S).choose → ConnectedSpace S → V(L).Finite → E(L).Finite →
      (renderable γ δ S).choose L → ∃ l : ℕ, 1 ≤ l ∧ ∀ α β : Type,
        let R := ↥(finiteIncidences α β).exists.choose
        ∀ (G : Graph α β) (n : ℕ) (T : Set (R × R)) (hv : V(G).Finite) (he : E(G).Finite),
          let H := (incidenceOfGraph α β).choose G hv he
          (tanglesOn α β).exists.choose H n T →
          ¬ (controlledGraph α β γ δ).choose G L T → ¬ (largeSpan S α β).choose G H T n l := by
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.boundaryBase.choose → surfaceFacts.choose → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.paintedClaim.choose ∧ spanAlternatives.choose ∧ spanForces.choose

def H2 : Prop := sphereSpans.choose

def H3 : Prop := spanAlternatives.choose → sphereSpans.choose → spanForces.choose →
  ∀ γ δ : Type, closedArrangement.choose γ δ

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := fun a b c e h => ⟨(a e h).1,c (a e h).2.1 b (a e h).2.2⟩

end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
