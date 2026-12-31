import OMAReductions.R_arxiv_2504_19201_R2_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_arxiv_2504_19201_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n m : ℕ, n ≤ 150 → ∀ (G : Graph (Fin n) (Fin m)),
    (∀ (e : Fin m) (v : Fin n), ¬ G.IsLoopAt e v) →
    (∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3) →
    OMA.S_arxiv_2504_19201.Bridgeless G →
    (¬ ∃ φ : Fin m → Sym2 (Finset (Fin 5)),
      (∀ e ∈ G.edgeSet, ∃ u w : Finset (Fin 5),
        u.card = 2 ∧ w.card = 2 ∧ Disjoint u w ∧ φ e = s(u, w)) ∧
      (∀ v ∈ G.vertexSet, ∀ e₁ ∈ G.incidenceSet v, ∀ e₂ ∈ G.incidenceSet v,
        e₁ ≠ e₂ → φ e₁ ≠ φ e₂ ∧
          ∃ u : Finset (Fin 5), u.card = 2 ∧ u ∈ φ e₁ ∧ u ∈ φ e₂)) →
    ∃ J : Fin 4 → Set (Fin m),
      (∀ i, J i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Odd (OMA.S_arxiv_2504_19201.degreeIn G (J i) v)) ∧
      (∀ e ∈ G.edgeSet, (∃ i, e ∈ J i) ∧ {i : Fin 4 | e ∈ J i}.ncard ≤ 2) ∧
      10 * {v : Fin n | ∃ i, OMA.S_arxiv_2504_19201.degreeIn G (J i) v = 3}.ncard ≤
        G.vertexSet.ncard

def H2 : Prop :=
  ∀ n m : ℕ, 150 < n → n ≤ 300 → ∀ (G : Graph (Fin n) (Fin m)),
    (∀ (e : Fin m) (v : Fin n), ¬ G.IsLoopAt e v) →
    (∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3) →
    OMA.S_arxiv_2504_19201.Bridgeless G →
    (¬ ∃ φ : Fin m → Sym2 (Finset (Fin 5)),
      (∀ e ∈ G.edgeSet, ∃ u w : Finset (Fin 5),
        u.card = 2 ∧ w.card = 2 ∧ Disjoint u w ∧ φ e = s(u, w)) ∧
      (∀ v ∈ G.vertexSet, ∀ e₁ ∈ G.incidenceSet v, ∀ e₂ ∈ G.incidenceSet v,
        e₁ ≠ e₂ → φ e₁ ≠ φ e₂ ∧
          ∃ u : Finset (Fin 5), u.card = 2 ∧ u ∈ φ e₁ ∧ u ∈ φ e₂)) →
    ∃ J : Fin 4 → Set (Fin m),
      (∀ i, J i ⊆ G.edgeSet) ∧
      (∀ i, ∀ v ∈ G.vertexSet, Odd (OMA.S_arxiv_2504_19201.degreeIn G (J i) v)) ∧
      (∀ e ∈ G.edgeSet, (∃ i, e ∈ J i) ∧ {i : Fin 4 | e ∈ J i}.ncard ≤ 2) ∧
      10 * {v : Fin n | ∃ i, OMA.S_arxiv_2504_19201.degreeIn G (J i) v = 3}.ncard ≤
        G.vertexSet.ncard

theorem main : H1 → H2 → OMA.R_arxiv_2504_19201_R2_H2_R1.H1 := by
  intro h1 h2 n m hhi
  by_cases h : n ≤ 150
  · exact h1 n m h
  · exact h2 n m (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2504_19201_R2_H2_R1_H1_R1
