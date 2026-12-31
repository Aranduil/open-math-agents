import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
theorem transactions (α β : Type) :
    let D := ↥(finiteSocieties α β).choose
    ∃ q : D → Set (Graph α β) → Bool → Prop, ∀ S A b,
      q S A b ↔
        let G := S.val.1
        let O := S.val.2.1
        let w := (clockOrder α).choose O S.val.2.2
        let side := fun x y => {z ∈ O \ {x,y} | w [x,z,y]}
        let path := fun P x y => (graphTrails α β).choose G P x y ∧ x ≠ y ∧ x ∈ O ∧ y ∈ O
        let ends := {x | ∃ P ∈ A, ∃ y, path P x y}
        let basic := ∃ X Y : Set α,
          ((∀ P ∈ A, ∃ x y, path P x y) ∧ A.Pairwise (fun P Q => Disjoint V(P) V(Q))) ∧
          (X ⊆ O ∧ Y ⊆ O ∧ Disjoint X Y ∧ X ∪ Y = O ∧
            ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ∀ c ∈ Y, ∀ d ∈ Y, c ≠ d →
              ¬ (w [a,c,b,d] ∨ w [d,b,c,a])) ∧
          ∀ P ∈ A, ∃ x ∈ X, ∃ y ∈ Y, path P x y
        if b then basic ∧ ∀ P ∈ A, ¬ (P ∈ A ∧ ∃ x y, path P x y ∧
          (Disjoint (side x y) ends ∨ Disjoint (side y x) ends))
        else basic := by
  intro D
  exact ⟨_,fun _ _ _ => Iff.rfl⟩

theorem regionalOrder (α β : Type) :
    let D := ↥(finiteSocieties α β).choose
    ∃ q : D → D → Graph α β → Prop, ∀ S B N, q S B N ↔
      let G := S.val.1
      let K := B.val.1
      ((K ≤ G ∧ N ≤ G ∧ V(K) ∪ V(N) = V(G) ∧ E(K) ∪ E(N) = E(G) ∧ Disjoint E(K) E(N)) ∧
        S.val.2.1 ⊆ V(N)) ∧ B.val.2.1 = V(K) ∩ V(N) := by
  intro D
  exact ⟨_,fun _ _ _ => Iff.rfl⟩

theorem discOrder (α : Type) :
    let P := EuclideanSpace ℝ (Fin 2)
    let bd := fun A : Set P => closure A ∩ closure (univ \ A)
    let z := Complex.orthonormalBasisOneI.repr.symm
    ∃ q : Set α → (α → α) → (α → Set P) → Set P → Prop, ∀ B f v D,
      q B f v D ↔ ∃ φ : Circle ≃ₜ ↥(bd D),
        (∀ x ∈ interior D, let g := fun t : ℝ => z (φ (Circle.exp t)).1 - z x; 0 < (open Classical in
                             if h : ∃ L : ℝ → ℝ, Continuous L ∧
                               ∀ t, g t = ‖g t‖ * Complex.exp (L t * Complex.I)
                             then h.choose (2*Real.pi) - h.choose 0 else 0)) ∧
        (∀ a ∈ B, v a ⊆ bd D) ∧
        ∀ a b c, (clockOrder α).choose B f [a,b,c] →
          ∃ i j k : ℝ, i < j ∧ j < k ∧ k < i+2*Real.pi ∧
            (φ (Circle.exp i)).1 ∈ v a ∧ (φ (Circle.exp j)).1 ∈ v b ∧ (φ (Circle.exp k)).1 ∈ v c := by
  intro P bd z
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

theorem planarDrawing (α β : Type) :
    let P := EuclideanSpace ℝ (Fin 2)
    ∃ q : Graph α β → Set P → (α → Set P) → (β → Set P) → Prop, ∀ G U v e, q G U v e ↔
      ∃ (A : Set P) (K : Graph P (Set P)), (drawingSets P).choose U A ∧ V(K) = A ∧
        (∀ a x y, K.IsLink a x y ↔ a ∈ (cellsOn P).exists.choose U A ∧ x ∈ A ∧ y ∈ A ∧
          closure a ∩ A = {x,y}) ∧
        ∃ (p : V(G) ≃ V(K)) (r : E(G) ≃ E(K)),
          (∀ (a : E(G)) (x y : V(G)), G.IsLink a x y ↔ K.IsLink (r a) (p x) (p y)) ∧
          v = (fun x => {u | ∃ h : x ∈ V(G), (p ⟨x,h⟩).1 = u}) ∧
          e = (fun a => ⋃ h : a ∈ E(G), (r ⟨a,h⟩).1) := by
  intro P
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

theorem outerDisc (α β : Type) :
    let P := EuclideanSpace ℝ (Fin 2)
    let bd := fun A : Set P => closure A ∩ closure (univ \ A)
    let disc := fun A : Set P => Nonempty (↥(Metric.closedBall (0 : P) 1) ≃ₜ A)
    ∃ q : Set α → (α → α) → Set α → (α → α) → Graph α β →
      (α → Set P) → (β → Set P) → Set P → Set P → Prop, ∀ B f I g G v e D F,
      q B f I g G v e D F ↔ ∃ U, (planarDrawing α β).choose G U v e ∧
        disc D ∧ F ⊆ D ∧ U ⊆ D \ interior F ∧
        (∀ x ∈ V(G), v x ⊆ bd D ↔ x ∈ B) ∧ (∀ x ∈ V(G), v x ⊆ bd F ↔ x ∈ I) ∧
        (discOrder α).choose B f v D ∧ ((F = ∅ ∧ I = ∅) ∨ disc F ∧ (discOrder α).choose I g v F) := by
  intro P bd disc
  exact ⟨_,fun _ _ _ _ _ _ _ _ _ => Iff.rfl⟩

theorem ruralRing (α β : Type) :
    let D := ↥(finiteSocieties α β).choose
    ∃ q : D → D → Graph α β → Prop, ∀ S A G, q S A G ↔
      ∃ v e U F, (outerDisc α β).choose S.val.2.1 S.val.2.2 A.val.2.1 A.val.2.2 G v e U F := by
  intro D
  exact ⟨_,fun _ _ _ => Iff.rfl⟩

theorem lowOrder :
    ∃ q : Prop, q ↔ ∀ α β : Type,
      let D := ↥(finiteSocieties α β).choose
      ∀ (S : D) (p : ℕ),
        let G := S.val.1
        let cut := fun k (K N : Graph α β) =>
          (((K ≤ G ∧ N ≤ G ∧ V(K) ∪ V(N) = V(G) ∧ E(K) ∪ E(N) = E(G) ∧ Disjoint E(K) E(N)) ∧
            S.val.2.1 ⊆ V(N)) ∧ (V(K) ∩ V(N)).ncard ≤ k ∧ V(N) ≠ V(G))
        2 ≤ p → p ≠ 3 → (∀ k < 3, ∀ K N, ¬ cut k K N) →
        (∀ k < 4, ∀ K N, ¬ (cut k K N ∧ V(N).ncard + 2 ≤ V(G).ncard)) →
        (∀ A, (transactions α β).choose S A true → A.ncard ≠ p) →
        ∃ (B : D) (N : Graph α β), (regionalOrder α β).choose S B N ∧ (ruralRing α β).choose S B N ∧
          ∀ A, (transactions α β).choose B A false → A.ncard ≤ 3*p+7 := by
  exact ⟨_,Iff.rfl⟩

theorem orderedDiscs (α β : Type) :
    let D := ↥(finiteSocieties α β).choose
    let P := EuclideanSpace ℝ (Fin 2)
    let bd := fun A : Set P => closure A ∩ closure (univ \ A)
    let disc := fun A : Set P => Nonempty (↥(Metric.closedBall (0 : P) 1) ≃ₜ A)
    let G := fun s : D => s.val.1
    let B := fun s : D => s.val.2.1
    let O := fun s : D => s.val.2.2
    ∃ q : ∀ k : ℕ, D → D → (Fin k → D) → Prop, ∀ k S X A, q k S X A ↔
      (G X ≤ G S ∧ (∀ i, G (A i) ≤ G S) ∧ V(G X) ∪ (⋃ i, V(G (A i))) = V(G S) ∧
       E(G X) ∪ (⋃ i, E(G (A i))) = E(G S) ∧ (∀ i, Disjoint E(G X) E(G (A i))) ∧
       Pairwise (fun i j => Disjoint E(G (A i)) E(G (A j))) ∧
       (∀ i, V(G X) ∩ V(G (A i)) ⊆ B X ∩ B (A i)) ∧
       (∀ i j, i ≠ j → V(G (A i)) ∩ V(G (A j)) ⊆ B (A i) ∩ B (A j)) ∧
       B S ⊆ B X ∪ ⋃ i, B (A i)) ∧
      ∃ (U F : Set P) (L : Fin k → Set P) (v : α → P),
        disc U ∧ (disc F ∧ F ⊆ U) ∧ (∀ i, disc (L i) ∧ L i ⊆ U) ∧
        (discOrder α).choose (B X) (O X) (fun x => {v x}) F ∧
        (∀ i, (discOrder α).choose (B (A i)) (O (A i)) (fun x => {v x}) (L i)) ∧
        (discOrder α).choose (B S) (O S) (fun x => {v x}) U ∧
        (∀ i, F ∩ L i ⊆ v '' (B X ∩ B (A i))) ∧
        (∀ i j, i ≠ j → L i ∩ L j ⊆ v '' (B (A i) ∩ B (A j))) ∧
        F ∩ bd U ⊆ v '' (B X ∩ B S) ∧
        (∀ i, L i ∩ bd U ⊆ v '' (B (A i) ∩ B S)) ∧
        InjOn v (B X ∪ ⋃ i, B (A i)) := by
  intro D P bd disc G B O
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

theorem transactionBound :
    ∃ q : Prop, q ↔ ∀ α β : Type,
      let D := ↥(finiteSocieties α β).choose
      ∀ (S : D) (p : ℕ), 2 ≤ p → p ≠ 3 →
        (∀ A, (transactions α β).choose S A true → A.ncard ≠ p) →
        ∃ (k : ℕ) (X : D) (A : Fin k → D), (orderedDiscs α β).choose k S X A ∧
          (∀ i, (A i).val.2.1.ncard ≤ 3) ∧
          (∀ Y, (transactions α β).choose X Y false → Y.ncard ≤ 3*p+9) := by
  exact ⟨_,Iff.rfl⟩

theorem uncrossed :
    ∃ q : Prop, q ↔ ∀ α β : Type,
      let D := ↥(finiteSocieties α β).choose
      ∀ S : D, (∀ Y, (transactions α β).choose S Y true → Y.ncard ≠ 2) →
        ∃ (k : ℕ) (X : D) (A : Fin k → D), (orderedDiscs α β).choose k S X A ∧
          X.val.2.1 = ∅ ∧ (∀ i, (A i).val.2.1.ncard ≤ 3) := by
  exact ⟨_,Iff.rfl⟩

theorem ringWalk (α β : Type) :
    ∃ q : Graph α β → Graph α β → Prop, ∀ G P, q G P ↔
      P ≤ G ∧ ∃ (a : α) (L : List α) (F : List β),
        (∀ r : α → α → List α → List β → Prop, (∀ v ∈ V(P), r v v [v] []) →
          (∀ u v w e l f, P.IsLink e u v → r v w l f → r u w (u :: l) (e :: f)) →
          r a a L F) ∧ (L.tail.Nodup ∧ F.Nodup) ∧ 0 < F.length ∧
        V(P) = {x | x ∈ L} ∧ E(P) = {e | e ∈ F} := by
  exact ⟨_,fun _ _ => Iff.rfl⟩

theorem rings (α β : Type) :
    let D := ↥(finiteSocieties α β).choose
    let P := EuclideanSpace ℝ (Fin 2)
    let bd := fun A : Set P => closure A ∩ closure (univ \ A)
    let disc := fun A : Set P => Nonempty (↥(Metric.closedBall (0 : P) 1) ≃ₜ A)
    ∃ q : D → D → Graph α β → ℕ → Prop, ∀ S A G n, q S A G n ↔
      ∃ v e U F, (outerDisc α β).choose S.val.2.1 S.val.2.2 A.val.2.1 A.val.2.2 G v e U F ∧
        ∃ C : Fin n → Graph α β, (∀ i, (ringWalk α β).choose G (C i)) ∧
          Pairwise (fun i j => Disjoint V(C i) V(C j)) ∧
          ∃ L : Fin n → Set P, (∀ i, disc (L i) ∧
            bd (L i) = (⋃ x ∈ V(C i), v x) ∪ (⋃ a ∈ E(C i), closure (e a))) ∧
            (∀ i, F ⊆ L i ∧ L i ⊆ U) ∧ (∀ i j, i ≤ j → L i ⊆ L j) := by
  intro D P bd disc
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

theorem acrossRing :
    ∃ q : Prop, q ↔ ∀ α β : Type,
      let D := ↥(finiteSocieties α β).choose
      ∀ (S A : D) (G : Graph α β) (p : ℕ) (Y : Set (Graph α β)),
        (regionalOrder α β).choose S A G → (ruralRing α β).choose S A G →
        (transactions α β).choose S Y true → p ≤ Y.ncard →
        ∃ X, (transactions α β).choose A X true ∧ p ≤ X.ncard := by
  exact ⟨_,Iff.rfl⟩

theorem manyRings :
    ∃ q : Prop, q ↔ ∀ α β : Type,
      let D := ↥(finiteSocieties α β).choose
      ∀ (S A : D) (G : Graph α β) (p : ℕ) (X : Set α) (Y : Set (Graph α β)),
        let B := S.val.2.1
        let I := A.val.2.1
        let H := S.val.1
        let ends := fun P x y => (graphTrails α β).choose H P x y ∧ x ≠ y ∧ x ∈ B ∧ y ∈ B
        2 ≤ p → p ≠ 3 → (regionalOrder α β).choose S A G → (ruralRing α β).choose S A G →
        (rings α β).choose S A G (p+5) →
        (X ⊆ B ∧ ∃ P : Fin X.ncard → Graph α β,
          (∀ i, ∃ x ∈ X, ∃ y ∈ I, (graphTrails α β).choose G (P i) x y ∧
            V(P i) ∩ B = {x} ∧ V(P i) ∩ I = {y}) ∧ Pairwise (fun i j => Disjoint V(P i) V(P j))) →
        2*p+8 ≤ X.ncard → (transactions α β).choose S Y true → p ≤ Y.ncard →
        ∃ W, (transactions α β).choose S W true ∧ p ≤ W.ncard ∧
          {x | ∃ P ∈ W, ∃ y, ends P x y} ⊆ X ∧
          ∀ P ∈ W, Disjoint (V(P) \ {x | ∃ y, (graphTrails α β).choose H P x y}) B := by
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := boundaryDiscs.choose → surfaceFacts.choose → lowOrder.choose

def H2 : Prop := boundaryDiscs.choose → surfaceFacts.choose → lowOrder.choose → transactionBound.choose ∧ uncrossed.choose

def H3 : Prop := boundaryDiscs.choose → surfaceFacts.choose → acrossRing.choose ∧ manyRings.choose

def H4 : Prop := boundaryDiscs.choose → surfaceFacts.choose → metricFacts.choose → connectDiscs.choose →
  farEdge.choose → widePaths.choose → transactionBound.choose → uncrossed.choose → acrossRing.choose → manyRings.choose →
    addHorn.choose ∧ addHair.choose ∧ spanOrSplit.choose

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro a b c d e f m u g w
  exact d e f m u g w (b e f (a e f)).1 (b e f (a e f)).2 (c e f).1 (c e f).2

end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
