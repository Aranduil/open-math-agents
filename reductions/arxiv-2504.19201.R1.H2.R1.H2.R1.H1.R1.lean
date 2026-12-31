import OMAReductions.R_arxiv_2504_19201_R1_H2_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_arxiv_2504_19201_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n m : ℕ, n ≤ 150 → ∀ (G : Graph (Fin n) (Fin m)),
    (∀ (e : Fin m) (v : Fin n), ¬ G.IsLoopAt e v) →
    (∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3) →
    OMA.S_arxiv_2504_19201.Bridgeless G →
    (∀ S : Set (Fin n), S ⊆ G.vertexSet → S.Nonempty →
      (∀ e x y, G.IsLink e x y → x ∈ S → y ∈ S) → S = G.vertexSet) →
    (¬ ∃ c : Fin m → Fin 3, ∀ v ∈ G.vertexSet, Set.InjOn c (G.incidenceSet v)) →
    (∃ C : Fin 5 → Set (Fin m),
      (∀ i, C i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Even (OMA.S_arxiv_2504_19201.degreeIn G (C i) v)) ∧
      (∀ e ∈ G.edgeSet, {i : Fin 5 | e ∈ C i}.ncard = 2)) →
    (¬ ∃ φ : Fin m → Sym2 (Finset (Fin 5)),
      ∀ v ∈ G.vertexSet, ∃ u : Finset (Fin 5),
        u.card = 2 ∧
        Set.BijOn φ (G.incidenceSet v)
          {c : Sym2 (Finset (Fin 5)) |
            ∃ w : Finset (Fin 5), w.card = 2 ∧ Disjoint u w ∧ c = s(u, w)}) →
    ∃ J : Fin 4 → Set (Fin m),
      (∀ i, J i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Odd (OMA.S_arxiv_2504_19201.degreeIn G (J i) v)) ∧
      (∀ e ∈ G.edgeSet, (∃ i, e ∈ J i) ∧ {i : Fin 4 | e ∈ J i}.ncard ≤ 2) ∧
      10 * {v : Fin n | ∃ i, OMA.S_arxiv_2504_19201.degreeIn G (J i) v = 3}.ncard ≤
        G.vertexSet.ncard

/-! ### Facts about indicators -/

def H2 : Prop :=
  ∀ n m : ℕ, 150 < n → n ≤ 300 → ∀ (G : Graph (Fin n) (Fin m)),
    (∀ (e : Fin m) (v : Fin n), ¬ G.IsLoopAt e v) →
    (∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3) →
    OMA.S_arxiv_2504_19201.Bridgeless G →
    (∀ S : Set (Fin n), S ⊆ G.vertexSet → S.Nonempty →
      (∀ e x y, G.IsLink e x y → x ∈ S → y ∈ S) → S = G.vertexSet) →
    (¬ ∃ c : Fin m → Fin 3, ∀ v ∈ G.vertexSet, Set.InjOn c (G.incidenceSet v)) →
    (∃ C : Fin 5 → Set (Fin m),
      (∀ i, C i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Even (OMA.S_arxiv_2504_19201.degreeIn G (C i) v)) ∧
      (∀ e ∈ G.edgeSet, {i : Fin 5 | e ∈ C i}.ncard = 2)) →
    (¬ ∃ φ : Fin m → Sym2 (Finset (Fin 5)),
      ∀ v ∈ G.vertexSet, ∃ u : Finset (Fin 5),
        u.card = 2 ∧
        Set.BijOn φ (G.incidenceSet v)
          {c : Sym2 (Finset (Fin 5)) |
            ∃ w : Finset (Fin 5), w.card = 2 ∧ Disjoint u w ∧ c = s(u, w)}) →
    ∃ J : Fin 4 → Set (Fin m),
      (∀ i, J i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Odd (OMA.S_arxiv_2504_19201.degreeIn G (J i) v)) ∧
      (∀ e ∈ G.edgeSet, (∃ i, e ∈ J i) ∧ {i : Fin 4 | e ∈ J i}.ncard ≤ 2) ∧
      10 * {v : Fin n | ∃ i, OMA.S_arxiv_2504_19201.degreeIn G (J i) v = 3}.ncard ≤
        G.vertexSet.ncard

/-! ### Facts about indicators -/

theorem main : H1 → H2 → OMA.R_arxiv_2504_19201_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n m hhi
  by_cases h : n ≤ 150
  · exact h1 n m h
  · exact h2 n m (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2504_19201_R1_H2_R1_H2_R1_H1_R1
