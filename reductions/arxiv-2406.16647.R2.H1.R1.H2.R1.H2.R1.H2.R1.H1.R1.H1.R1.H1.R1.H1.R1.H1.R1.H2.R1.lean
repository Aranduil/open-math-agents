import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
theorem farEdge :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S],
      let R := ↥(finiteIncidences S (Set S)).exists.choose
      ∀ (U V : Set S) (θ : ℕ) (T : Set (R × R)) (d : Set S → Set S → ℕ),
        let A := (edgeAtoms S).choose U V
        let E := (cellsOn S).exists.choose U V
        (drawingSets S).choose U V → (sealedSurface S).choose → ConnectedSpace S →
        (tangleDistances S).choose U V θ T d →
        2 ≤ E.ncard → ∀ {c : Set S}, c ∈ A → ∃ e ∈ E, d c e = θ := by
  exact ⟨_,Iff.rfl⟩

theorem widePaths :
    ∃ q : Prop, q ↔ ∀ (S : Type) [TopologicalSpace S] [T2Space S],
      (sealedSurface S).choose → ConnectedSpace S → ∀ p : ℕ, ∃ l : ℕ, 1 ≤ l ∧
      let m := p*(p-1)/2
      let B := ↥(finiteIncidences S (Set S)).exists.choose
      ∀ α β : Type, let R := ↥(finiteIncidences α β).exists.choose
      ∀ (G : Graph α β) (k n : ℕ) (T : Set (R × R)) (hv : V(G).Finite) (he : E(G).Finite)
        (U V : Set S) (K : Graph α β) (v : S → α) (e : Set S → β)
        (W : Set (B × B)) (d : Set S → Set S → ℕ)
        (s t : Fin m → S) (Q : Fin m → Graph α β),
        let J := (incidenceOfGraph α β).choose G hv he
        (tanglesOn α β).exists.choose J k T →
        (surfaceSpans S α β).choose G J k n T U V K v e W →
        (tangleDistances S).choose U V n W d → l ≤ n →
        (∀ i, s i ∈ V ∧ t i ∈ V ∧ s i ≠ t i) →
        Injective s → Injective t → Disjoint (range s) (range t) →
        (∀ x ∈ range s ∪ range t, ∀ y ∈ range s ∪ range t, x ≠ y → l ≤ d {x} {y}) →
        (∀ i, let a := v (s i)
              let b := v (t i)
              K ≤ G ∧ (graphTrails α β).choose G (Q i) a b ∧ a ≠ b ∧ a ∈ V(K) ∧ b ∈ V(K) ∧
                V(Q i) ∩ V(K) = {a,b} ∧ Disjoint E(Q i) E(K)) →
        Pairwise (fun i j => Disjoint V(Q i) V(Q j)) →
        (controlledGraph α β (Fin p) (Sym2 (Fin p))).choose G (allLinks p).choose T := by
  exact ⟨_,Iff.rfl⟩

def H1 : Prop := boundaryDiscs.choose → surfaceFacts.choose → farEdge.choose

def H2 : Prop := boundaryDiscs.choose → surfaceFacts.choose → metricFacts.choose → connectDiscs.choose →
  farEdge.choose → spanForces.choose ∧ widePaths.choose

def H3 : Prop := boundaryDiscs.choose → surfaceFacts.choose → metricFacts.choose → connectDiscs.choose →
  farEdge.choose → widePaths.choose → spanAlternatives.choose

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro a b c e f ⟨m,d⟩
  obtain ⟨u,v⟩ := b e f m d (a e f)
  exact ⟨c e f m d (a e f) v,u⟩

end OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
