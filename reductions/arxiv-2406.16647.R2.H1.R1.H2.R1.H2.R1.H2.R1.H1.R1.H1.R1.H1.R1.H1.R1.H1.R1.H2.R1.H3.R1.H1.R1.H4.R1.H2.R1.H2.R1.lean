import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
theorem subChart (S : Type) [TopologicalSpace S] :
    ∃ q : Set S → Set S → Set S → Set S × Set S, ∀ U V X, q U V X =
      let E := (cellsOn S).exists.choose U V
      let J := {e | e ∈ E ∧ e ⊆ X} ∩ E
      let Y := ((V ∩ X) ∩ V) ∪ ⋃ e ∈ J, closure e ∩ V
      (Y ∪ ⋃ e ∈ J, closure e,Y) := by
  exact ⟨_,fun _ _ _ => rfl⟩

theorem listedOn (S : Type) [TopologicalSpace S] :
    ∃ q : Set S → List S → Prop, ∀ F l, q F l ↔
      ∃ (f : Circle ≃ₜ F) (t : ℕ → ℝ), StrictMono t ∧ (∀ i < l.length, t i < t 0 + 2*Real.pi) ∧
        ∀ (i : ℕ) (h : i < l.length), ((f (Circle.exp (t i)) : F) : S) = l[i] := by
  exact ⟨_,fun _ _ => Iff.rfl⟩

theorem pathStrip (S : Type) [TopologicalSpace S] :
    let E := (cellsOn S).exists.choose
    ∃ q : Set S → Set S → Set S → ∀ k : ℕ, (Fin k → S) → (Fin k → S) →
      (Fin k → Set S) → (Fin k → Set S) → Prop, ∀ U V X k a b M N, q U V X k a b M N ↔
        let Z := (subChart S).choose U V X
        (∀ i, (drawingSets S).choose (M i) (N i) ∧ (carryPaths S).choose (M i) (N i) (a i) (b i) ∧
          N i ⊆ Z.2 ∧ E (M i) (N i) ⊆ E Z.1 Z.2) ∧
        Pairwise (fun i j => Disjoint (M i) (M j)) ∧ Z.1 = ⋃ i, M i := by
  intro E
  exact ⟨_,fun _ _ _ _ _ _ _ _ => Iff.rfl⟩

theorem distantStrip :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S],
      let R := ↥(finiteIncidences S (Set S)).exists.choose
      ∀ (U V F D : Set S) (k n : ℕ) (T W : Set (R × R)) (d : Set S → Set S → ℕ)
        (a b : Fin k → S) (M N e : Fin k → Set S) (i j : Fin k),
        let Z := (subChart S).choose U V (closure (univ \ D))
        let L := List.ofFn a ++ (List.ofFn b).reverse
        (drawingSets S).choose U V → (sealedSurface S).choose → ConnectedSpace S → 2 ≤ k → 2*k < n →
        (isCellular S).choose U → Nonempty (Circle ≃ₜ F) → F ∩ U ⊆ V →
        Nonempty (↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ D) →
        closure D ∩ closure (univ \ D) = F → L.Nodup → (listedOn S).choose F L →
        range a ∪ range b = F ∩ V →
        (pathStrip S).choose U V D k a b M N → (∀ l, e l ∈ (cellsOn S).exists.choose (M l) (N l)) →
        (isCellular S).choose Z.1 → (drawingTangle S).choose Z.1 Z.2 n T →
        (inheritsOn S).choose U V Z.1 Z.2 n W T → (tangleDistances S).choose U V n W d →
        (freeVertices S (Set S)).choose Z.2 T n (F ∩ Z.2) →
        i.val = 0 → j.val = k-1 → 2*k ≤ d (e i) (e j) := by
  exact ⟨_,Iff.rfl⟩
theorem respectsCuts (S : Type) [TopologicalSpace S] :
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    let ed := (cellsOn S).exists.choose
    let P := EuclideanSpace ℝ (Fin 2)
    ∃ q : Set S → Set S → ℕ → Set (R × R) → Prop, ∀ U V k T, q U V k T ↔
      let trim := fun (D : Set S) =>
        (V ∩ D,{e | e ∈ ed U V ∧ e ⊆ D},
          fun (e : Set S) (x : S) => (e ∈ ed U V ∧ x ∈ V ∧ x ∈ closure e) ∧ e ⊆ D ∧ x ∈ D)
      ConnectedSpace S ∧
      ∀ F : Set S, Nonempty (Circle ≃ₜ F) → F ∩ U ⊆ V → (F ∩ V).ncard < k →
        ∃ D : Set S, Nonempty (↥(Metric.closedBall (0 : P) 1) ≃ₜ D) ∧
          closure D ∩ closure (univ \ D) = F ∧
          ∃ A B : R, A.1 = trim D ∧ B.1 = trim (closure (univ \ D)) ∧ (A,B) ∈ T := by
  intro R ed P
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

theorem capsOn (S T : Type) [TopologicalSpace S] [TopologicalSpace T] (k : ℕ) :
    let P := EuclideanSpace ℝ (Fin 2)
    let bd := fun (X : Type) [TopologicalSpace X] => {x : X | ¬ ∃ U : Set X, IsOpen U ∧
      x ∈ U ∧ Nonempty (U ≃ₜ ↥(Metric.ball (0 : P) 1))}
    let surface := fun (X : Type) [TopologicalSpace X] => CompactSpace X ∧ T2Space X ∧
      ∀ x : X, ∃ (U : Set X) (V : Set (EuclideanHalfSpace 2)), IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ Nonempty (U ≃ₜ V)
    ∃ q : (Fin k → Set S) → (A : Set S) → Set S → (A → T) → (Fin k → Set T) → Prop,
      ∀ C A B j D, q C A B j D ↔
      ((sealedSurface S).choose ∧ ConnectedSpace S) ∧ (∀ i, Nonempty (Circle ≃ₜ C i)) ∧
      (∀ i l, i ≠ l → Disjoint (C i) (C l)) ∧ surface A ∧ surface B ∧ A ∪ B = univ ∧
      A ∩ B = (⋃ i, C i) ∧ (↑) '' bd A = (⋃ i, C i) ∧ (↑) '' bd B = (⋃ i, C i) ∧
      (sealedSurface T).choose ∧ IsEmbedding j ∧
      (∀ i, IsOpen (D i) ∧ Nonempty (↥(Metric.ball (0 : P) 1) ≃ₜ D i)) ∧
      (∀ i, closure (D i) ∩ closure (univ \ D i) = j '' ((↑) ⁻¹' C i)) ∧
      (∀ i l, i ≠ l → Disjoint (D i) (D l)) ∧ (range j)ᶜ = ⋃ i, D i := by
  intro P bd surface
  exact ⟨_,fun _ _ _ _ _ => Iff.rfl⟩

theorem drawingSide (S : Type) [TopologicalSpace S] :
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    let E := (cellsOn S).exists.choose
    ∃ q : Set S → Set S → ℕ → Set (R × R) → Prop, ∀ U V n T, q U V n T ↔
      ∃ H : R, H.val = (V,E U V,fun e v => e ∈ E U V ∧ v ∈ V ∧ v ∈ closure e) ∧
        (tanglesOn S (Set S)).exists.choose H n T := by
  intro R E
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

theorem crossesOver (S T : Type) [TopologicalSpace S] [TopologicalSpace T] (A : Set S) (j : A → T) :
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    let B := ↥(finiteIncidences T (Set T)).exists.choose
    let E := (cellsOn S).exists.choose
    ∃ q : Set S → Set S → Set T → Set T → ℕ → Set (B × B) → Set (R × R) → Prop,
      ∀ U V M N n W Z, q U V M N n W Z ↔
      ∃ H : R, H.val = (V,E U V,fun e v => e ∈ E U V ∧ v ∈ V ∧ v ∈ closure e) ∧
        ∀ X Y : R, (X,Y) ∈ Z ↔ (separationsOn S (Set S)).exists.choose H X Y ∧
          (X.val.1 ∩ Y.val.1).ncard < n ∧ ∃ p ∈ W,
          p.1.val.1 = j '' ((↑) ⁻¹' X.val.1) ∧ p.2.val.1 = j '' ((↑) ⁻¹' Y.val.1) ∧
          (∀ e ∈ (cellsOn T).exists.choose M N, e ∈ p.1.val.2.1 ↔ ∃ f ∈ X.val.2.1, e = j '' ((↑) ⁻¹' f)) ∧
          (∀ e ∈ (cellsOn T).exists.choose M N, e ∈ p.2.val.2.1 ↔ ∃ f ∈ Y.val.2.1, e = j '' ((↑) ⁻¹' f)) := by
  intro R B E
  exact ⟨_,fun _ _ _ _ _ _ _ => Iff.rfl⟩

theorem handleBound :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S]
      (T : Type) [TopologicalSpace T] [T2Space T],
      let R := ↥(finiteIncidences S (Set S)).exists.choose
      let J := ↥(finiteIncidences T (Set T)).exists.choose
      ∀ (C : Fin 2 → Set S) (A B : Set S) (j : A → T) (D : Fin 2 → Set T)
        (U V : Set S) (M N : Set T) (n : ℕ) (W : Set (J × J)) (Z : Set (R × R))
        (X Y : Fin n → Set S) (a b : Fin n → S),
        (drawingSets S).choose U V → (drawingSets T).choose M N →
        (sealedSurface S).choose → ConnectedSpace S →
        (capsOn S T 2).choose C A B j D → ConnectedSpace T →
        Nonempty (B ≃ₜ {p : EuclideanSpace ℝ (Fin 2) | 1 ≤ p 0 ^ 2 + p 1 ^ 2 ∧ p 0 ^ 2 + p 1 ^ 2 ≤ 2}) →
        (M = j '' ((↑) ⁻¹' U) ∧ N = j '' ((↑) ⁻¹' V)) →
        C 0 ∩ U ⊆ V → C 1 ∩ U ⊆ V → (V ∩ C 0).ncard = n → (V ∩ C 1).ncard = n →
        (∀ i, a i ∈ V ∩ C 0 ∧ b i ∈ V ∩ C 1) →
        (pathStrip S).choose U V B n a b X Y →
        (∀ F : Set S, Nonempty (unitInterval ≃ₜ F) → F ∩ U ⊆ V → F ⊆ A →
          (F ∩ C 0).Nonempty → (F ∩ C 1).Nonempty → n ≤ (F ∩ V).ncard) →
        (drawingSide T).choose M N n W → (respectsCuts T).choose M N n W →
        (freeVertices T (Set T)).choose N W n (j '' ((↑) ⁻¹' (V ∩ C 0))) →
        (freeVertices T (Set T)).choose N W n (j '' ((↑) ⁻¹' (V ∩ C 1))) →
        (crossesOver S T A j).choose U V M N n W Z → (respectsCuts S).choose U V n Z := by
  exact ⟨_,Iff.rfl⟩

theorem crosscapBound :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S]
      (T : Type) [TopologicalSpace T] [T2Space T],
      let R := ↥(finiteIncidences S (Set S)).exists.choose
      let J := ↥(finiteIncidences T (Set T)).exists.choose
      ∀ (C : Fin 1 → Set S) (A B : Set S) (j : A → T) (D : Fin 1 → Set T)
        (U V : Set S) (M N : Set T) (n : ℕ) (W : Set (J × J)) (Z : Set (R × R))
        (X Y : Fin n → Set S) (a b : Fin n → S),
        (drawingSets S).choose U V → (drawingSets T).choose M N →
        2 ≤ n → (sealedSurface S).choose → ConnectedSpace S →
        (capsOn S T 1).choose C A B j D → ConnectedSpace T →
        Nonempty (B ≃ₜ Quotient (Relation.EqvGen.setoid (fun p q : unitInterval × unitInterval =>
          p.1 = 0 ∧ q.1 = 1 ∧ q.2 = unitInterval.symm p.2))) →
        (M = j '' ((↑) ⁻¹' U) ∧ N = j '' ((↑) ⁻¹' V)) →
        C 0 ∩ U ⊆ V → (V ∩ C 0).ncard = 2*n →
        (List.ofFn a ++ List.ofFn b).Nodup → (listedOn S).choose (C 0) (List.ofFn a ++ List.ofFn b) →
        range a ∪ range b = V ∩ C 0 →
        (pathStrip S).choose U V B n a b X Y →
        (drawingSide T).choose M N n W → (respectsCuts T).choose M N n W →
        (∀ L ⊆ j '' ((↑) ⁻¹' (V ∩ C 0)), L.ncard ≤ n → (freeVertices T (Set T)).choose N W n L) →
        (crossesOver S T A j).choose U V M N n W Z → (respectsCuts S).choose U V n Z := by
  exact ⟨_,Iff.rfl⟩
theorem separatedPath :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S],
      let R := ↥(finiteIncidences S (Set S)).exists.choose
      ∀ (U V M N : Set S) (n : ℕ) (T : Set (R × R)) (d : Set S → Set S → ℕ)
        (A B : R) (u v : S), (drawingSets S).choose U V → (drawingSets S).choose M N →
        (sealedSurface S).choose → ConnectedSpace S → (tangleDistances S).choose U V n T d →
        u ∈ V → v ∈ V → (carryPaths S).choose M N u v →
        (N ⊆ V ∧ (cellsOn S).exists.choose M N ⊆ (cellsOn S).exists.choose U V) →
        (A,B) ∈ T → N ⊆ A.val.1 → d {u} {v} ≤ 2 * (A.val.1 ∩ B.val.1).ncard := by
  exact ⟨_,Iff.rfl⟩

theorem minorBlocks (α β : Type) :
    let R := ↥(finiteIncidences α β).exists.choose
    ∃ q : Graph α β → ℕ → Set (R × R) → Prop, ∀ G p T, q G p T ↔
      ∃ K : Fin p → Graph α β,
        (∀ i, K i ≤ G ∧ V(K i).Nonempty ∧ V(K i).Nonempty ∧
          ∀ x ∈ V(K i), ∀ y ∈ V(K i), Relation.ReflTransGen (K i).Adj x y) ∧
        (∀ i j, i ≠ j → Disjoint V(K i) V(K j)) ∧
        (∀ i j, i < j → ∃ e ∈ E(G), ∃ u ∈ V(K i), ∃ v ∈ V(K j), G.IsLink e u v) ∧
        ∀ A B : R, (A,B) ∈ T → (A.val.1 ∩ B.val.1).ncard < p → ∀ i, ¬ V(K i) ⊆ A.val.1 := by
  intro R
  exact ⟨_,fun _ _ _ => Iff.rfl⟩

theorem crossingPaths (S α β : Type) [TopologicalSpace S] :
    let R := ↥(finiteIncidences S (Set S)).exists.choose
    let edges := (cellsOn S).exists.choose
    ∃ q : Graph α β → Graph α β → (S → α) → Set S → Set S → ℕ → Set (R × R) →
      Set S → Graph α β → Graph α β → Prop, ∀ G K v U V n W r L M, q G K v U V n W r L M ↔
      let path := fun (P : Graph α β) (a b : α) => K ≤ G ∧ (graphTrails α β).choose G P a b ∧
        a ≠ b ∧ a ∈ V(K) ∧ b ∈ V(K) ∧ V(P) ∩ V(K) = {a,b} ∧ Disjoint E(P) E(K)
      r ∈ (connectedComponentIn (univ \ U)) '' (univ \ U) ∧
      ∃ (X Y : Set S) (a b c d : S), (drawingSets S).choose X Y ∧
        (drawnCycles S).choose X Y ∧ (Y ⊆ V ∧ edges X Y ⊆ edges U V) ∧ X = closure r ∩ closure (univ \ r) ∧
        a ∈ Y ∧ b ∈ Y ∧ c ∈ Y ∧ d ∈ Y ∧ [a,b,c,d].Nodup ∧
        (∃ φ : Circle ≃ₜ X, ∃ l m p t : ℝ, 0 ≤ l ∧ l < m ∧ m < p ∧ p < t ∧ t < 2*Real.pi ∧
          (φ (Circle.exp l)).1 = a ∧ (φ (Circle.exp m)).1 = b ∧
          (φ (Circle.exp p)).1 = c ∧ (φ (Circle.exp t)).1 = d) ∧
        (freeVertices S (Set S)).choose V W n {a,b,c,d} ∧ Disjoint V(L) V(M) ∧
        path L (v a) (v c) ∧ path M (v b) (v d) := by
  intro R edges
  exact ⟨_,fun _ _ _ _ _ _ _ _ _ _ => Iff.rfl⟩

theorem independentEyes :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S],
      (sealedSurface S).choose → ConnectedSpace S → ∀ p : ℕ, ∃ m l : ℕ,
      let B := ↥(finiteIncidences S (Set S)).exists.choose
      ∀ α β : Type, let R := ↥(finiteIncidences α β).exists.choose
      ∀ (G : Graph α β) (k n : ℕ) (T : Set (R × R)) (hv : V(G).Finite) (he : E(G).Finite)
        (U V : Set S) (K : Graph α β) (v : S → α) (e : Set S → β)
        (W : Set (B × B)) (d : Set S → Set S → ℕ),
        let J := (incidenceOfGraph α β).choose G hv he
        (tanglesOn α β).exists.choose J k T →
        (surfaceSpans S α β).choose G J k n T U V K v e W →
        (tangleDistances S).choose U V n W d → p ≤ k → l ≤ n →
        (∃ (r : Fin m → Set S) (P Q : Fin m → Graph α β), Injective r ∧
          (∀ i, (crossingPaths S α β).choose G K v U V n W (r i) (P i) (Q i)) ∧
          (∀ i j, i ≠ j → d (r i) (r j) = n) ∧
          ∀ i j, i ≠ j → Disjoint (V(P i) ∪ V(Q i)) (V(P j) ∪ V(Q j))) →
        (minorBlocks α β).choose G p T := by
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := boundaryDiscs.choose → surfaceFacts.choose → slopeFacts.choose → distantStrip.choose

def H2 : Prop := boundaryDiscs.choose → surfaceFacts.choose → handleBound.choose ∧ crosscapBound.choose

def H3 : Prop := boundaryDiscs.choose → surfaceFacts.choose → metricFacts.choose → connectDiscs.choose →
  separatedPath.choose ∧ independentEyes.choose

def H4 : Prop := boundaryDiscs.choose → surfaceFacts.choose → metricFacts.choose → connectDiscs.choose →
  farEdge.choose → widePaths.choose → transactionBound.choose → uncrossed.choose → acrossRing.choose →
  manyRings.choose → slopeFacts.choose → metricRestriction.choose → excision.choose →
  distantStrip.choose → handleBound.choose → crosscapBound.choose → separatedPath.choose → independentEyes.choose →
  addHorn.choose ∧ addHair.choose ∧ spanOrSplit.choose

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 :=
  fun a b c g e f m d x w t u i l z j k =>
    g e f m d x w t u i l z j k (a e f z) (b e f).1 (b e f).2 (c e f m d).1 (c e f m d).2

end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
