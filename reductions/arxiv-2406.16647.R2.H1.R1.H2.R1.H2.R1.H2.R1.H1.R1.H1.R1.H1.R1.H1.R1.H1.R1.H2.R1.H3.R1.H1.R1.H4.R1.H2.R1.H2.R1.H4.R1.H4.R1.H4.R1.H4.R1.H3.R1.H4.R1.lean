import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
theorem drawnIn (S α β : Type) [TopologicalSpace S] :
    ∃ q : Graph α β → Set S → Set S → Graph α β → (S → α) → (Set S → β) → Prop,
      ∀ G U V K f e, q G U V K f e ↔
        (drawingSets S).choose U V ∧ K ≤ G ∧ BijOn f V V(K) ∧ BijOn e ((cellsOn S).exists.choose U V) E(K) ∧
        ∀ a ∈ (cellsOn S).exists.choose U V, ∀ x ∈ V, K.Inc (e a) (f x) ↔ x ∈ closure a := by
  exact ⟨_,fun _ _ _ _ _ _ => Iff.rfl⟩

theorem smallDiscs (S α β : Type) [TopologicalSpace S] :
    let R := ↥(finiteSocieties α β).choose
    ∃ q : Graph α β → Set S → Set S → (S → α) → (Set S → β) → Set R → (R → Set S) → (α → S) → Prop,
      ∀ G U V f e A D p, q G U V f e A D p ↔
        (dividedGraph α β).choose G A ∧ (∀ t ∈ A, t.val.2.1.ncard ≤ 3) ∧
        (discArrangement α β S).choose A D p ∧
        (∀ x ∈ V, f x ∈ (⋃ t ∈ A, t.val.2.1) → p (f x) = x) ∧
        (∀ t ∈ A, U ∩ (closure (D t) ∩ closure (univ \ D t)) = {x ∈ V | f x ∈ t.val.2.1}) ∧
        (∀ t ∈ A, ∀ x ∈ V, x ∈ D t ↔ f x ∈ V(t.val.1)) ∧
        (∀ t ∈ A, ∀ a ∈ (cellsOn S).exists.choose U V, a ⊆ D t ↔ e a ∈ E(t.val.1)) := by
  intro R
  exact ⟨_,fun _ _ _ _ _ _ _ _ => Iff.rfl⟩
theorem graphView (P α β : Type) [TopologicalSpace P] :
    ∃ q : Graph α β → Set P → (α → P) → (β → Set P) → Prop, ∀ G U v e, q G U v e ↔
      ∃ (A : Set P) (K : Graph P (Set P)), (drawingSets P).choose U A ∧ V(K) = A ∧
        (∀ a x y, K.IsLink a x y ↔ a ∈ (cellsOn P).exists.choose U A ∧ x ∈ A ∧ y ∈ A ∧
          closure a ∩ A = {x,y}) ∧
        ∃ (p : V(G) ≃ V(K)) (r : E(G) ≃ E(K)),
          (∀ (a : E(G)) (x y : V(G)), G.IsLink a x y ↔ K.IsLink (r a) (p x) (p y)) ∧
          (∀ x : V(G), (p x).1 = v x.1) ∧
          e = (fun a => ⋃ h : a ∈ E(G), (r ⟨a,h⟩).1) := by
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

theorem reducedDrawing :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S] (α β : Type),
      let R := ↥(finiteSocieties α β).choose
      let bd := fun X : Set S => closure X ∩ closure (univ \ X)
      let disc := fun X : Set S => Nonempty (↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ X)
      let paths := fun (G : Graph α β) (X : Set α) (x y : α) =>
        ∃ P, (graphTrails α β).choose G P x y ∧ V(P) ∩ X = {x,y}
      ∀ (U V B Z : Set S) (G K : Graph α β) (f : S → α) (e : Set S → β)
        (A : Set R) (D : R → Set S) (p : α → S),
        (sealedSurface S).choose → (drawnIn S α β).choose G U V K f e → disc B → Z ⊆ B →
        (∀ F : Set S, F ⊆ Z → Nonempty (Circle ≃ₜ F) → F ∩ U ⊆ V → (F ∩ V).ncard ≤ 2 →
          ∃ X : Set S, X ⊆ Z ∧ disc X ∧ bd X = F ∧
            (X ∩ U ⊆ F ∨ ∃ u v : S, u ≠ v ∧ F ∩ V = {u,v} ∧ (linesInRegion S).choose U V X u v)) →
        (smallDiscs S α β).choose G U V f e A D p →
        (∀ t ∈ A, D t ⊆ Z) →
        (∀ t ∈ A, ∀ P : Graph α β, P ≤ t.val.1 → t.val.2.1 ⊆ V(P) →
          (K.induce (V(K) ∩ V(t.val.1))).restrict E(t.val.1) ≤ P → E(P).Nonempty →
          (∀ u ∈ t.val.2.1, ∀ v ∈ t.val.2.1, u ≠ v →
            paths t.val.1 t.val.2.1 u v → paths P t.val.2.1 u v) → P = t.val.1) →
        ∃ (L : Set S) (g : α → S) (w : β → Set S),
          (graphView S α β).choose G L g w ∧ L ⊆ (⋃ t ∈ A, D t) ∧
          (∀ x ∈ (⋃ t ∈ A, t.val.2.1), g x = p x) ∧ (∀ x ∈ V, g (f x) = x) ∧
          (∀ a ∈ (cellsOn S).exists.choose U V, w (e a) = a) ∧
          ∀ x ∈ V(G), ∃ t ∈ A, g x ∈ D t ∧ (g x ∈ bd (D t) → x ∈ t.val.2.1) := by
  exact ⟨_,Iff.rfl⟩
theorem locallySmall (S α β : Type) [TopologicalSpace S] :
    let R := ↥(finiteSocieties α β).choose
    let Q := ↥(finiteIncidences S (Set S)).exists.choose
    let E' := (cellsOn S).exists.choose
    ∃ q : Graph α β → Set S → Set S → (S → α) → (Set S → β) → Set (Q × Q) → Set R → Prop,
      ∀ G U V f e T A, q G U V f e T A ↔
        ∃ H : Q, H.val = (V,E' U V,fun a x => a ∈ E' U V ∧ x ∈ V ∧ x ∈ closure a) ∧
        ∀ t ∈ A, ∀ L : Graph α β,
          (t.val.1 ≤ G ∧ L ≤ G ∧ V(t.val.1) ∪ V(L) = V(G) ∧ E(t.val.1) ∪ E(L) = E(G) ∧
            Disjoint E(t.val.1) E(L)) → V(t.val.1) ∩ V(L) = t.val.2.1 →
          ∃ X Y : Q, (separationsOn S (Set S)).exists.choose H X Y ∧
            X.val.1 = {x ∈ V | f x ∈ V(t.val.1)} ∧ Y.val.1 = {x ∈ V | f x ∈ V(L)} ∧
            X.val.2.1 = {a ∈ E' U V | e a ∈ E(t.val.1)} ∧ Y.val.2.1 = {a ∈ E' U V | e a ∈ E(L)} ∧ (X,Y) ∈ T := by
  intro R Q E'
  exact ⟨_,fun _ _ _ _ _ _ _ => Iff.rfl⟩

theorem componentsOf (α β : Type) :
    let connected := fun G : Graph α β => V(G).Nonempty ∧ ∀ u ∈ V(G), ∀ v ∈ V(G),
      ∀ R : α → α → Prop, (∀ x ∈ V(G), R x x) →
        (∀ x y z e, G.IsLink e x y → R y z → R x z) → R u v
    ∃ q : Graph α β → Set (Graph α β), ∀ G, q G =
      {C | C ≤ G ∧ connected C ∧ ∀ K : Graph α β, C ≤ K → K ≤ G → connected K → K = C} := by
  intro connected
  exact ⟨_,fun _ => rfl⟩

theorem bridgesOf (α β : Type) :
    ∃ q : Graph α β → Graph α β → Graph α β → Prop, ∀ G H J, q G H J ↔
      H ≤ G ∧ J ≤ G ∧
      ((∃ e ∈ E(G) \ E(H), ∃ u ∈ V(H), ∃ v ∈ V(H),
        G.IsLink e u v ∧ V(J) = {u,v} ∧ E(J) = {e}) ∨
      (∃ C ∈ (componentsOf α β).choose (G.induce (V(G) \ V(H))),
        V(J) = V(C) ∪ {v ∈ V(H) | ∃ e ∈ E(G), ∃ u ∈ V(C), G.IsLink e u v} ∧
        E(J) = E(C) ∪ {e ∈ E(G) | ∃ u ∈ V(C), ∃ v ∈ V(H), G.IsLink e u v})) := by
  exact ⟨_,fun _ _ _ => Iff.rfl⟩

theorem cyclicOrderOn (S α β : Type) [TopologicalSpace S] :
    let R := ↥(finiteSocieties α β).choose
    ∃ q : R → (α → S) → Set S → Prop, ∀ t p F, q t p F ↔
      Nonempty (Circle ≃ₜ F) ∧ ∃ φ : Circle ≃ₜ F, (∀ v ∈ t.val.2.1, p v ∈ F) ∧
        ∀ x y z, (clockOrder α).choose t.val.2.1 t.val.2.2 [x,y,z] →
          ∃ i j k : ℝ, i < j ∧ j < k ∧ k < i + 2 * Real.pi ∧
            (φ (Circle.exp i)).1 = p x ∧ (φ (Circle.exp j)).1 = p y ∧ (φ (Circle.exp k)).1 = p z := by
  intro R
  exact ⟨_,fun _ _ _ => Iff.rfl⟩

theorem pulledGraph (S α β : Type) :
    let R := ↥(finiteSocieties α β).choose
    ∃ q : Graph α β → Set R → (R → Set S) → (α → S) → Set S → Graph α β, ∀ G A D p X,
      q G A D p X =
        (G.induce (((⋃ t ∈ {t ∈ A | D t ⊆ X}, V(t.val.1)) ∪
          {v ∈ (⋃ t ∈ A, t.val.2.1) | p v ∈ X}) ∩ V(G))).restrict
          (⋃ t ∈ {t ∈ A | D t ⊆ X}, E(t.val.1)) := by
  intro R
  exact ⟨_,fun _ _ _ _ _ => rfl⟩

theorem normalBoundary (S α β : Type) :
    let R := ↥(finiteSocieties α β).choose
    ∃ q : Set R → (R → Set S) → (α → S) → Set S → Prop, ∀ A D p X, q A D p X ↔
      ∀ t ∈ A, X ∩ D t ⊆ p '' t.val.2.1 := by
  intro R
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

theorem exteriorCycle (S : Type) [TopologicalSpace S] :
    ∃ q : Set S → Set S → Prop, ∀ U V, q U V ↔
      ∃ M N, (drawingSets S).choose M N ∧ (drawnCycles S).choose M N ∧
        N ⊆ V ∧ (cellsOn S).exists.choose M N ⊆ (cellsOn S).exists.choose U V := by
  exact ⟨_,fun _ _ => Iff.rfl⟩
theorem rerouting :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S] (α β : Type),
      let R := ↥(finiteSocieties α β).choose
      let Q := ↥(finiteIncidences S (Set S)).exists.choose
      let E' := (cellsOn S).exists.choose
      let bd := fun X : Set S => closure X ∩ closure (univ \ X)
      ∀ (M G L J : Graph α β) (Y Z : Set (Graph α β)) (U V : Set S)
        (K : Graph α β) (f : S → α) (e : Set S → β)
        (K' : Graph α β) (f' : S → α) (e' : Set S → β)
        (n k b : ℕ) (T : Set (Q × Q)) (d : Set S → Set S → ℕ) (z : Set S)
        (A : Set R) (D : R → Set S) (p : α → S),
        let join := fun B : Set (Graph α β) => (M.induce (⋃ P ∈ B, V(P))).restrict (⋃ P ∈ B, E(P))
        let union := fun X Y : Graph α β => (M.induce (V(X) ∪ V(Y))).restrict (E(X) ∪ E(Y))
        let atoms := (edgeAtoms S).choose U V
        let view := (subChart S).choose U V
        (drawnIn S α β).choose M U V K f e → (drawnIn S α β).choose L U V K' f' e' →
        (sealedSurface S).choose → ConnectedSpace S → V(M).Finite → E(M).Finite →
        (rigidRegions S).choose U V → (tangleDistances S).choose U V n T d → z ∈ atoms →
        k ≠ 1 → k ≠ 3 → 2*k+8 ≤ b → Even b → 16*b+17 ≤ n →
        (∀ P ∈ Y, (bridgesOf α β).choose M K P) → (∀ P ∈ Z, (bridgesOf α β).choose M K P) →
        Disjoint Y Z → J = join Y → L = join {K,join Z} → G = union L J →
        (∀ x ∈ V, f' x = f x) → (∀ a ∈ E' U V, e' a = e a) →
        (∀ x ∈ V, f x ∈ V(J) → d z {x} < b) →
        (smallDiscs S α β).choose L U V f' e' A D p → (locallySmall S α β).choose L U V f' e' T A →
        ∃ (B X : Set S) (W : Set (Q × Q)) (g : Set S → Set S → ℕ)
          (F : Graph α β) (u : S → α) (r : Set S → β) (t h : R),
          let C := view (univ \ B)
          let N := view (closure (univ \ X))
          let path := fun P x y => (graphTrails α β).choose t.val.1 P x y ∧
            x ≠ y ∧ x ∈ t.val.2.1 ∧ y ∈ t.val.2.1
          (drawnIn S α β).choose M C.1 C.2 F u r ∧
          (zoneAround S).choose U V d (3*b+3) z B ∧ (leavesZone S).choose U V T d n (3*b+3) B W g ∧
          Nonempty (↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ X) ∧
          (normalBoundary S α β).choose A D p (bd X) ∧ B ⊆ X ∧
          (∀ a ∈ atoms, (a ∩ X).Nonempty → d z a ≤ 3*b+6) ∧
          (∀ a ∈ atoms, d z a < b → a ⊆ X \ bd X) ∧
          (exteriorCycle S).choose N.1 N.2 ∧ (rigidRegions S).choose C.1 C.2 ∧
          (∀ x ∈ C.2, u x = f x) ∧ (∀ a ∈ E' C.1 C.2, r a = e a) ∧
          t.val.1 = G ∧ t.val.2.1 = u '' (C.2 ∩ bd B) ∧
          (∃ i : α → S, (∀ x ∈ t.val.2.1, i x ∈ C.2 ∩ bd B ∧ u (i x) = x) ∧
            (cyclicOrderOn S α β).choose t i (bd B)) ∧
          h.val.1 = union J ((pulledGraph S α β).choose L A D p X) ∧
          (h.val.2.1 = {x ∈ (⋃ s ∈ A, s.val.2.1) | p x ∈ bd X} ∧ (cyclicOrderOn S α β).choose h p (bd X)) ∧
          ((∃ (P : Set (Graph α β)) (O : Set S), (transactions α β).choose t P true ∧ k ≤ P.ncard ∧
            (∀ I ∈ P, ∀ a b, path I a b → (pathBetween α β).choose M F I a b) ∧
            O ⊆ C.2 ∩ bd B ∧ {x | ∃ I ∈ P, ∃ y, path I x y} = u '' O ∧
            (freeVertices S (Set S)).choose C.2 W (n-4*(3*b+3)-2) O) ∨
            (∀ P, (transactions α β).choose h P true → ¬ k ≤ P.ncard)) := by
  exact ⟨_,Iff.rfl⟩
theorem drawingEye (S α β : Type) [TopologicalSpace S] :
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    let E' := (cellsOn S).exists.choose
    ∃ q : Graph α β → Set S → Set S → Graph α β → (S → α) → ℕ → Set (R × R) → Set S → Prop,
      ∀ G U V K f n T X, q G U V K f n T X ↔
        X ∈ connectedComponentIn (univ \ U) '' (univ \ U) ∧
        ∃ (L W : Set S) (a b c h : S) (P Q : Graph α β),
          (drawingSets S).choose L W ∧ (drawnCycles S).choose L W ∧
          (W ⊆ V ∧ E' L W ⊆ E' U V) ∧ L = closure X ∩ closure (univ \ X) ∧
          a ∈ W ∧ b ∈ W ∧ c ∈ W ∧ h ∈ W ∧ [a,b,c,h].Nodup ∧
          (circleOrder S).choose L a b c h ∧ (freeVertices S (Set S)).choose V T n {a,b,c,h} ∧
          Disjoint V(P) V(Q) ∧ (pathBetween α β).choose G K P (f a) (f c) ∧
          (pathBetween α β).choose G K Q (f b) (f h) := by
  intro R E'
  exact ⟨_,fun _ _ _ _ _ _ _ _ => Iff.rfl⟩

theorem localDiscs :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S] (α β : Type),
      let R := ↥(finiteSocieties α β).choose
      let Q := ↥(finiteIncidences S (Set S)).exists.choose
      ∀ (G : Graph α β) (U V : Set S) (K : Graph α β) (f : S → α) (e : Set S → β)
        (n m : ℕ) (T : Set (Q × Q)) (d : Set S → Set S → ℕ),
        (drawnIn S α β).choose G U V K f e → (sealedSurface S).choose → ConnectedSpace S →
        V(G).Finite → E(G).Finite → (rigidRegions S).choose U V → (tangleDistances S).choose U V n T d →
        12 ≤ m → Even m → 16*m+17 ≤ n →
        (¬ ∃ (P : Graph α β) (a b : S), a ∈ V ∧ b ∈ V ∧
          (pathBetween α β).choose G K P (f a) (f b) ∧ m ≤ d {a} {b}) →
        (∀ (z B : Set S) (W : Set (Q × Q)) (g : Set S → Set S → ℕ)
          (F : Graph α β) (u : S → α) (r : Set S → β),
          let C := (subChart S).choose U V (univ \ B)
          (drawnIn S α β).choose G C.1 C.2 F u r →
          (zoneAround S).choose U V d (3*m+3) z B → (leavesZone S).choose U V T d n (3*m+3) B W g →
          (rigidRegions S).choose C.1 C.2 →
          (∀ x ∈ C.2, u x = f x) →
          (∀ a ∈ (cellsOn S).exists.choose C.1 C.2, r a = e a) →
          ¬ (drawingEye S α β).choose G C.1 C.2 F u (n-4*(3*m+3)-2) W B) →
        ∃ (A : Set R) (D : R → Set S) (p : α → S),
          (smallDiscs S α β).choose G U V f e A D p ∧ (locallySmall S α β).choose G U V f e T A := by
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := boundaryDiscs.choose → surfaceFacts.choose → reducedDrawing.choose

def H2 : Prop := boundaryDiscs.choose → surfaceFacts.choose → metricFacts.choose → slopeFacts.choose →
  acrossRing.choose → manyRings.choose → circuitsInside.choose → fieldExistence.choose →
  reducedDrawing.choose → rerouting.choose

def H3 : Prop := boundaryDiscs.choose → surfaceFacts.choose → uncrossed.choose → remoteSide.choose →
  rerouting.choose → localDiscs.choose

def H4 : Prop := boundaryDiscs.choose → surfaceFacts.choose → metricFacts.choose → farEdge.choose →
  transactionBound.choose → slopeFacts.choose → metricRestriction.choose → excision.choose →
  separatedPath.choose → independentEyes.choose → clearedDistance.choose → remoteSide.choose →
  sewCross.choose → drawnStrip.choose → rerouting.choose → localDiscs.choose → spanOrSplit.choose

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H4 := by
  intro a b c g e f m x t u i l z j k s h y α β ε v w
  have r := b e f m z i l β ε (a e f)
  exact g e f m x t z j k s h y α v w r (c e f u α r)

end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1
