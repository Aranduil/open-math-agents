import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
theorem pathBetween (α β : Type) :
    ∃ p : Graph α β → Graph α β → Graph α β → α → α → Prop, ∀ G K P a b,
      p G K P a b ↔ K ≤ G ∧ (graphTrails α β).choose G P a b ∧ a ≠ b ∧ a ∈ V(K) ∧
        b ∈ V(K) ∧ V(P) ∩ V(K) = {a,b} ∧ Disjoint E(P) E(K) := by
  exact ⟨_,fun _ _ _ _ _ => Iff.rfl⟩

theorem animals (S α β : Type) [TopologicalSpace S] :
    let R := ↥(finiteIncidences α β).exists.choose
    let B := ↥(finiteIncidences S (Set S)).exists.choose
    ∃ q : Graph α β → R → Set (R × R) → ℕ → ℕ → ℕ → ℕ → ℕ → Prop, ∀ G J T k a b l r,
    q G J T k a b l r ↔
      ∃ (U V : Set S) (K : Graph α β) (v : S → α) (e : Set S → β) (n : ℕ)
        (W : Set (B × B)) (d : Set S → Set S → ℕ) (X : Set α) (Y : Set S),
        1 ≤ l ∧ l ≤ n ∧ (surfaceSpans S α β).choose G J k n T U V K v e W ∧
        (tangleDistances S).choose U V n W d ∧
        X ⊆ V(G) \ V(K) ∧ X.ncard = a ∧ Y ⊆ V ∧ Y.ncard = b ∧
        (∀ x ∈ X, ∃ (P : Fin r → Graph α β) (u : Fin r → S),
          x ∈ V(G) \ V(K) ∧ (∀ i, u i ∈ V) ∧ (∀ i, (graphTrails α β).choose G (P i) x (v (u i))) ∧
          (∀ i, V(P i) ∩ V(K) = {v (u i)}) ∧
          (∀ i j, i ≠ j → V(P i) ∩ V(P j) = {x} ∧ Disjoint E(P i) E(P j)) ∧
          ∀ i j, i ≠ j → l ≤ d {u i} {u j}) ∧
        (∀ x ∈ Y, ∃ (y : S) (P : Graph α β), y ∈ V ∧ x ≠ y ∧
          (pathBetween α β).choose G K P (v x) (v y) ∧ Disjoint X V(P) ∧ l ≤ d {x} {y}) ∧
        (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → l ≤ d {x} {y}) := by
  intro R B
  exact ⟨_,fun _ _ _ _ _ _ _ _ => Iff.rfl⟩

theorem spanMove (S α β : Type) [TopologicalSpace S] :
    let R := ↥(finiteIncidences α β).exists.choose
    let B := ↥(finiteIncidences S (Set S)).exists.choose
    let A := (edgeAtoms S).choose
    let E := (cellsOn S).exists.choose
    let dist := fun (U V : Set S) (d : Set S → Set S → ℕ) (x y : S) =>
      sInf {k : ℕ | ∃ i ∈ A U V, ∃ j ∈ A U V, x ∈ i ∧ y ∈ j ∧ d i j = k}
    ∃ q : Graph α β → R → Set (R × R) → ℕ → ℕ → ℕ → Set S → Set S → (S → α) →
      (Set S → β) → Set (B × B) → (Set S → Set S → ℕ) →
      Set S → Set S → (S → α) → (Set S → β) → Set (B × B) → (Set S → Set S → ℕ) → Set S → Prop,
    ∀ G J T k n l U V v e W d U' V' v' e' W' d' z,
      q G J T k n l U V v e W d U' V' v' e' W' d' z ↔
        z ∈ A U V ∧ (∀ a ∈ A U V, l < d z a → a ∈ A U' V') ∧
        (∀ x ∈ V, l < d z {x} → x ∈ V' ∧ v' x = v x) ∧
        (∀ x ∈ E U V, l < d z x → x ∈ E U' V' ∧ e' x = e x) ∧
        4*l+2 < n ∧ (tangleDistances S).choose U V n W d ∧
        (tangleDistances S).choose U' V' (n-(4*l+2)) W' d' ∧
        ∀ x y, dist U V d x y ≤ dist U' V' d' x y + (4*l+2) := by
  intro R B A E dist
  exact ⟨_,fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl⟩

theorem stableSpan (S α β : Type) [TopologicalSpace S] :
    let R := ↥(finiteIncidences α β).exists.choose
    let B := ↥(finiteIncidences S (Set S)).exists.choose
    let step := fun V (K : Graph α β) (v : S → α) (G : Graph α β) (d : Set S → Set S → ℕ)
      (m : ℕ) (P : Graph α β) (x y : S) => x ∈ (V : Set S) ∧ y ∈ V ∧
        (pathBetween α β).choose G K P (v x) (v y) ∧ m ≤ d {x} {y}
    let δ := fun (U V : Set S) (d : Set S → Set S → ℕ) (x : S) (z : Set S) =>
      sInf {k : ℕ | ∃ a ∈ (edgeAtoms S).choose U V, x ∈ a ∧ d a z = k}
    ∃ q : Graph α β → R → Set (R × R) → ℕ → ℕ → ℕ → ℕ → Prop, ∀ G J T k l m h,
      q G J T k l m h ↔
        ∃ (U V : Set S) (K : Graph α β) (v : S → α) (e : Set S → β)
          (n : ℕ) (W : Set (B × B)) (d : Set S → Set S → ℕ),
          h ≤ n ∧ (surfaceSpans S α β).choose G J k n T U V K v e W ∧
          (tangleDistances S).choose U V n W d ∧ 4*l+m+2 ≤ n ∧
          (¬ ∃ P x y, step V K v G d m P x y) ∧
          ∀ (U' V' : Set S) (K' : Graph α β) (v' : S → α) (e' : Set S → β)
            (W' : Set (B × B)) (d' : Set S → Set S → ℕ) (z : Set S),
            (surfaceSpans S α β).choose G J k (n-(4*l+2)) T U' V' K' v' e' W' →
            (spanMove S α β).choose G J T k n l U V v e W d U' V' v' e' W' d' z →
            ∀ P x y, step V' K' v' G d' m P x y → ¬ (δ U V d x z ≤ l ∧ δ U V d y z ≤ l) := by
  intro R B step δ
  exact ⟨_,fun _ _ _ _ _ _ _ => Iff.rfl⟩

theorem addHorn :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S],
      (sealedSurface S).choose → ConnectedSpace S → ∀ p t a m : ℕ, 1 ≤ m →
      ∃ b h : ℕ, 1 ≤ h ∧ ∀ α β : Type,
        let R := ↥(finiteIncidences α β).exists.choose
        ∀ (G : Graph α β) (k : ℕ) (T : Set (R × R)) (hv : V(G).Finite) (he : E(G).Finite),
          let J := (incidenceOfGraph α β).choose G hv he
          (tanglesOn α β).exists.choose J k T →
          (animals S α β).choose G J T k a b h (t+1) →
          (animals S α β).choose G J T k (a+1) 0 m t ∨
          (controlledGraph α β (Fin p) (Sym2 (Fin p))).choose G (allLinks p).choose T := by
  exact ⟨_,Iff.rfl⟩

theorem addHair :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S],
      (sealedSurface S).choose → ConnectedSpace S → ∀ t a b l h f m : ℕ, 1 ≤ h → 3 ≤ f → 3 ≤ m →
      ∃ n r : ℕ, 1 ≤ n ∧ ∀ α β : Type,
        let R := ↥(finiteIncidences α β).exists.choose
        ∀ (G : Graph α β) (k : ℕ) (T : Set (R × R)) (hv : V(G).Finite) (he : E(G).Finite),
          let J := (incidenceOfGraph α β).choose G hv he
          (tanglesOn α β).exists.choose J k T →
          (animals S α β).choose G J T k a b n r →
          (∃ (S' : Type) (_ : TopologicalSpace S') (_ : T2Space S'),
            (sealedSurface S').choose ∧ ConnectedSpace S' ∧ (newHandle S S').choose true ∧
            (largeSpan S' α β).choose G J T k f) ∨
          (animals S α β).choose G J T k a (b+1) m t ∨
          ∃ (Z : Set α) (v : V(G.induce (V(G) \ Z)).Finite) (e : E(G.induce (V(G) \ Z)).Finite),
            Z ⊆ V(G) ∧ Z.ncard ≤ a+b^2*f^2/2 ∧ Z.ncard < k ∧
            (stableSpan S α β).choose (G.induce (V(G) \ Z))
              ((incidenceOfGraph α β).choose (G.induce (V(G) \ Z)) v e)
              ((deleteTangles α β).choose J T Z k) (k-Z.ncard) l (2*m) h := by
  exact ⟨_,Iff.rfl⟩

theorem spanOrSplit :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S],
      (sealedSurface S).choose → ConnectedSpace S → ∀ p f m : ℕ,
      ∃ c l r h : ℕ, 1 ≤ h ∧ ∀ α β : Type,
        let D := ↥(finiteSocieties α β).choose
        let R := ↥(finiteIncidences α β).exists.choose
        ∀ (G : Graph α β) (k : ℕ) (T : Set (R × R)) (hv : V(G).Finite) (he : E(G).Finite),
          let J := (incidenceOfGraph α β).choose G hv he
          (tanglesOn α β).exists.choose J k T →
          (stableSpan S α β).choose G J T k l m h →
          (∃ (S' : Type) (_ : TopologicalSpace S') (_ : T2Space S'),
            (sealedSurface S').choose ∧ ConnectedSpace S' ∧ (newHandle S S').choose false ∧
            (largeSpan S' α β).choose G J T k f) ∨
          (∃ (U : Set D) (d : D → Set S) (v : α → S),
            (dividedBy α β).choose G T U ∧ (restrictedType α β).choose G r c U ∧
            (discArrangement α β S).choose U d v) ∨
          (controlledGraph α β (Fin p) (Sym2 (Fin p))).choose G (allLinks p).choose T := by
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := boundaryDiscs.choose → surfaceFacts.choose → metricFacts.choose → connectDiscs.choose →
  farEdge.choose → widePaths.choose → addHorn.choose ∧ addHair.choose ∧ spanOrSplit.choose

def H2 : Prop := boundaryDiscs.choose → surfaceFacts.choose → metricFacts.choose → widePaths.choose →
  addHorn.choose → addHair.choose → spanOrSplit.choose → spanAlternatives.choose

theorem main : H1 → H2 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro a b e f m d x w
  obtain ⟨u,v,z⟩ := a e f m d x w
  exact b e f m w u v z

end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
