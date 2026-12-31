import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Adapted from GraphMinor 89c19b2f, M. Hajiaghayi & M. JafariRaviz, Apache-2.0.
theorem finiteSocieties (α β : Type) :
    ∃ q : Set (Graph α β × Set α × (α → α)), ∀ G B f, (G,B,f) ∈ q ↔
      (B.Finite ∧ BijOn f B B ∧ ∀ x ∈ B, ∀ y ∈ B, ∃ k : ℕ, (f^[k]) x = y) ∧
      V(G).Finite ∧ E(G).Finite ∧ B ⊆ V(G) := by
  exact ⟨{s | (s.2.1.Finite ∧ BijOn s.2.2 s.2.1 s.2.1 ∧
    ∀ x ∈ s.2.1, ∀ y ∈ s.2.1, ∃ k : ℕ, (s.2.2^[k]) x = y) ∧
    V(s.1).Finite ∧ E(s.1).Finite ∧ s.2.1 ⊆ V(s.1)}, fun _ _ _ => Iff.rfl⟩

theorem clockOrder (α : Type) :
    ∃ q : Set α → (α → α) → List α → Prop, ∀ B f L,
    q B f L ↔ L.Nodup ∧ (∀ v ∈ L, v ∈ B) ∧
      ∀ (i : ℕ) (hi : i < L.length),
        let y := L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))
        ∃ k : ℕ, 1 ≤ k ∧ (f^[k]) L[i] = y ∧ y ∈ L ∧
          ∀ j : ℕ, 1 ≤ j → j < k → (f^[j]) L[i] ∉ L := by
  exact ⟨_,fun _ _ _ => Iff.rfl⟩

theorem graphTrails (α β : Type) :
    ∃ q : Graph α β → Graph α β → α → α → Prop, ∀ G P a b, q G P a b ↔
      P ≤ G ∧ ∃ (L : List α) (F : List β),
        (∀ r : α → α → List α → List β → Prop, (∀ v ∈ V(P), r v v [v] []) →
          (∀ u v w e l f, P.IsLink e u v → r v w l f → r u w (u :: l) (e :: f)) →
          r a b L F) ∧ L.Nodup ∧ V(P) = {x | x ∈ L} ∧ E(P) = {e | e ∈ F} := by
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

theorem vortexOrder (α β : Type) :
    let D := ↥(finiteSocieties α β).choose
    ∃ q : D → ℕ → Prop, ∀ s r, q s r ↔
      let B := s.1.2.1
      let I := fun u v => {x ∈ B \ {u,v} | (clockOrder α).choose B s.1.2.2 [u,x,v]}
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
        ¬ ∃ P : Fin (r+1) → Graph α β, Pairwise (fun i j => Disjoint V(P i) V(P j)) ∧
          ∀ i, ∃ a ∈ I u v ∪ {u}, ∃ b ∈ I v u ∪ {v},
            (graphTrails α β).choose s.1.1 (P i) a b := by
  intro D
  exact ⟨_,fun _ _ => Iff.rfl⟩

theorem dividedGraph (α β : Type) :
    let D := ↥(finiteSocieties α β).choose
    ∃ q : Graph α β → Set D → Prop, ∀ G U, q G U ↔
      U.Finite ∧ (∀ s ∈ U, s.1.1 ≤ G) ∧
      (let J := (fun s : D => s.1.1) '' U
       (G.induce (⋃ P ∈ J, V(P))).restrict (⋃ P ∈ J, E(P)) = G) ∧
      (∀ s ∈ U, ∀ t ∈ U, s ≠ t → V(s.1.1) ∩ V(t.1.1) ⊆ s.1.2.1 ∩ t.1.2.1) ∧
      ∀ s ∈ U, ∀ t ∈ U, s ≠ t → Disjoint E(s.1.1) E(t.1.1) := by
  intro D
  exact ⟨_,fun _ _ => Iff.rfl⟩

theorem dividedBy (α β : Type) :
    let D := ↥(finiteSocieties α β).choose
    let R := ↥(finiteIncidences α β).exists.choose
    ∃ q : Graph α β → Set (R × R) → Set D → Prop, ∀ G T U, q G T U ↔
      (dividedGraph α β).choose G U ∧ ∀ s ∈ U, ∀ A B : R, (A,B) ∈ T →
        ¬(B.1.1 ⊆ V(s.1.1) ∧ B.1.2.1 ⊆ E(s.1.1)) := by
  intro D R
  exact ⟨_,fun _ _ _ => Iff.rfl⟩

theorem restrictedType (α β : Type) :
    let D := ↥(finiteSocieties α β).choose
    ∃ q : Graph α β → ℕ → ℕ → Set D → Prop, ∀ G r k U, q G r k U ↔
      (dividedGraph α β).choose G U ∧ {s ∈ U | 3 < s.1.2.1.ncard}.ncard ≤ k ∧
        ∀ s ∈ U, 3 < s.1.2.1.ncard → (vortexOrder α β).choose s r := by
  intro D
  exact ⟨_,fun _ _ _ _ => Iff.rfl⟩

theorem discArrangement (α β S : Type) [TopologicalSpace S] :
    let D := ↥(finiteSocieties α β).choose
    let P := EuclideanSpace ℝ (Fin 2)
    let b := fun (d : Set S) => closure d ∩ closure (Set.univ \ d)
    let B := {x : S | ¬∃ U : Set S, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ ↥(Metric.ball (0 : P) 1))}
    ∃ q : Set D → (D → Set S) → (α → S) → Prop, ∀ U d p, q U d p ↔
      (∀ s ∈ U, Nonempty (↥(Metric.closedBall (0 : P) 1) ≃ₜ ↥(d s)) ∧
        ∀ x ∈ s.1.2.1, p x ∈ b (d s)) ∧
      (∀ s ∈ U, ∀ t ∈ U, s ≠ t → d s ∩ d t ⊆ p '' (s.1.2.1 ∩ t.1.2.1)) ∧
      (∀ s ∈ U, d s ∩ B ⊆ p '' s.1.2.1) ∧
      InjOn p (⋃ s ∈ U, s.1.2.1) ∧
      (∀ s ∈ U, let F := b (d s)
                Nonempty (Circle ≃ₜ F) ∧ ∃ φ : Circle ≃ₜ F,
                  (∀ v ∈ s.1.2.1, p v ∈ F) ∧
                    ∀ x y z, (clockOrder α).choose s.1.2.1 s.1.2.2 [x,y,z] →
                      ∃ i j k : ℝ, i < j ∧ j < k ∧ k < i + 2 * Real.pi ∧
                        (φ (Circle.exp i)).1 = p x ∧ (φ (Circle.exp j)).1 = p y ∧
                        (φ (Circle.exp k)).1 = p z) ∧
      ∀ s ∈ U, ∀ t ∈ U, s ≠ t → 3 < s.1.2.1.ncard → 3 < t.1.2.1.ncard → Disjoint (d s) (d t) := by
  intro D P b B
  exact ⟨_,fun _ _ _ => Iff.rfl⟩

theorem renderable (γ δ S : Type) [TopologicalSpace S] :
    ∃ q : Graph γ δ → Prop, ∀ H, q H ↔
      ∃ (ν : γ → S) (edgeOf : δ → Set S), InjOn ν V(H) ∧
        (∀ e ∈ E(H), ∀ u v : γ, H.IsLink e u v → u ≠ v →
          ∃ f : unitInterval ≃ₜ ↥(edgeOf e), (f 0).1 = ν u ∧ (f 1).1 = ν v) ∧
        (∀ e ∈ E(H), ∀ v : γ, H.IsLoopAt e v → Nonempty (Circle ≃ₜ ↥(edgeOf e)) ∧ ν v ∈ edgeOf e) ∧
        (∀ e ∈ E(H), ∀ f ∈ E(H), e ≠ f → edgeOf e ∩ edgeOf f ⊆ ν '' V(H)) ∧
        (∀ e ∈ E(H), ∀ v ∈ V(H), ν v ∈ edgeOf e → H.Inc e v) := by
  exact ⟨_,fun _ => Iff.rfl⟩

theorem controlledGraph (α β γ δ : Type) :
    let R := ↥(finiteIncidences α β).exists.choose
    ∃ q : Graph α β → Graph γ δ → Set (R × R) → Prop, ∀ G L T, q G L T ↔
      ∃ (a : γ → Graph α β) (b : δ → β),
        (∀ v ∈ V(L), a v ≤ G ∧ V(a v).Nonempty ∧ V(a v).Nonempty ∧
          ∀ x ∈ V(a v), ∀ y ∈ V(a v), Relation.ReflTransGen (a v).Adj x y) ∧
        (∀ u ∈ V(L), ∀ v ∈ V(L), u ≠ v → Disjoint V(a u) V(a v)) ∧
        (∀ e ∈ E(L), ∀ u ∈ V(L), ∀ v ∈ V(L), u ≠ v → L.IsLink e u v →
          b e ∈ E(G) ∧ ∃ x ∈ V(a u), ∃ y ∈ V(a v), G.IsLink (b e) x y) ∧
        (∀ e ∈ E(L), ∀ v ∈ V(L), L.IsLoopAt e v →
          b e ∈ E(G) \ E(a v) ∧ ∃ x ∈ V(a v), ∃ y ∈ V(a v), G.IsLink (b e) x y) ∧
        InjOn b E(L) ∧
        ∀ A B : R, (A,B) ∈ T → (A.1.1 ∩ B.1.1).ncard < V(L).ncard →
          ∀ v ∈ V(L), ¬ V(a v) ⊆ A.1.1 := by
  intro R
  exact ⟨_,fun _ _ _ => Iff.rfl⟩

theorem incidenceOfGraph (α β : Type) :
    let R := ↥(finiteIncidences α β).exists.choose
    ∃ q : (G : Graph α β) → V(G).Finite → E(G).Finite → R, ∀ G hV hE,
      (q G hV hE).val = (V(G), E(G), fun e x => G.Inc e x) := by
  intro R
  have h (G : Graph α β) (hV : V(G).Finite) (hE : E(G).Finite) :
      (V(G), E(G), fun e x => G.Inc e x) ∈ (finiteIncidences α β).exists.choose :=
    ((finiteIncidences α β).exists.choose_spec _ _ _).mpr
      ⟨fun _ _ i => i.vertex_mem,fun _ _ i => i.edge_mem,hV,hE⟩
  exact ⟨fun G v e => ⟨_,h G v e⟩,fun _ _ _ => rfl⟩

theorem closedArrangement :
    ∃ q : Type → Type → Prop, ∀ γ δ, q γ δ ↔
      ∀ L : Graph γ δ, V(L).Finite → E(L).Finite →
        ∃ k r z m : ℕ, 1 ≤ m ∧ ∀ α β : Type,
          let D := ↥(finiteSocieties α β).choose
          let R := ↥(finiteIncidences α β).exists.choose
          ∀ (G : Graph α β) (n : ℕ) (T : Set (R × R)) (hv : V(G).Finite) (he : E(G).Finite),
            let H := (incidenceOfGraph α β).choose G hv he
            (tanglesOn α β).exists.choose H n T → m ≤ n → ¬ (controlledGraph α β γ δ).choose G L T →
            ∃ (Z : Set α) (U : Set D) (S : Type) (_ : TopologicalSpace S) (_ : T2Space S)
              (d : D → Set S) (p : α → S),
              Z ⊆ V(G) ∧ Z.ncard ≤ z ∧ Z.ncard < n ∧
              (CompactSpace S ∧ T2Space S ∧ ∀ x : S, ∃ A : Set S, IsOpen A ∧ x ∈ A ∧
                Nonempty (A ≃ₜ ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))) ∧
              ConnectedSpace S ∧ ¬ (renderable γ δ S).choose L ∧
              (dividedBy α β).choose (G.induce (V(G) \ Z)) ((deleteTangles α β).choose H T Z n) U ∧
              (restrictedType α β).choose (G.induce (V(G) \ Z)) r k U ∧
              (discArrangement α β S).choose U d p := by
  exact ⟨_,fun _ _ => Iff.rfl⟩

def H1 : Prop := OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.boundaryBase.choose → surfaceFacts.choose → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.paintedClaim.choose ∧ ∀ γ δ : Type, closedArrangement.choose γ δ

def H2 : Prop := (∀ γ δ : Type, closedArrangement.choose γ δ) →
  (∀ γ δ : Type, graphExclusion.choose γ δ)

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := fun a b e h => ⟨(a e h).1,b (a e h).2⟩

end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
