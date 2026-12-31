import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1_H2_R2

-- Reduction LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R1.H2.R2.H2.R1 of step LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R1.H2.R2.H2
-- Credit: @adavidzh


namespace OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1_H2_R2_H2_R1

open SimpleGraph Finset LovaszPlummerConjecture
open scoped Classical symmDiff
open OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (_hreg : ∀ u, G.degree u = 4) (v : V) (c : G.Walk v v), Nonempty V → IsHamiltonianCycle G c →
    (¬ ∃ (M : SimpleGraph V) (e : Sym2 V), M ≤ G ∧ e ∈ c.edges ∧
      (∀ u, M.degree u ≤ 1) ∧ (∀ u, M.degree u = 0 → u ∈ e) ∧
      (∀ f ∈ c.edges, f ∉ M.edgeSet)) →
    (¬ ∃ I : Finset V, I.Nonempty ∧
      (∀ x ∈ I, ∀ y ∈ I, s(x,y) ∉ c.edges) ∧
      (∀ u : V, u ∉ I → (∃ x ∈ I, s(u,x) ∈ c.edges) →
        ∃ w ∈ I, G.Adj u w ∧ s(u,w) ∉ c.edges)) →
    (∀ (n : ℕ) [NeZero n], ∀ _hn : 3 ≤ n, ∀ e : Fin n ≃ V,
      (∀ x y, s(x,y) ∈ c.edges ↔ ∃ i : Fin n, s(x,y) = s(e i,e (i+1))) →
      (¬ (∀ k : ℕ, ((univ : Finset (Fin n × Fin n)).filter fun p =>
        p.1.val < k ∧ k ≤ p.2.val ∧ G.Adj (e p.1) (e p.2) ∧
        s(e p.1,e p.2) ∉ c.edges).card ≤ 8)) ∧
      ∀ F : SimpleGraph (Fin n), Disjoint (cycleGraph n) F →
        cycleGraph n ⊔ F ≤ SimpleGraph.comap e G →
        ∀ B : Set (Fin n → Fin n), (fun i => i) ∈ B →
        (∀ p ∈ B, ∀ k : ℕ, 1 ≤ k → ∀ hk : k + 2 < n,
          (cycleGraph n ⊔ F).Adj (p ⟨n - 1, by omega⟩) (p ⟨k, by omega⟩) →
          (fun i : Fin n => p ⟨if i.val ≤ k then i.val else n + k - i.val, by split <;> omega⟩) ∈ B) →
        ∃ x, (∀ y, F.Reachable x y →
          y = ⟨n - 1, by omega⟩ ∨ (¬G.Adj (e y) (e 0) ∧ ∃ p ∈ B, p ⟨n - 1, by omega⟩ = y)) ∧
          Odd {y | F.Reachable x y}.ncard) →
    ∃ (w : V) (d : G.Walk w w), IsHamiltonianCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (_hreg : ∀ u, G.degree u = 4) (v : V) (c : G.Walk v v), ¬ Nonempty V → IsHamiltonianCycle G c →
    (¬ ∃ (M : SimpleGraph V) (e : Sym2 V), M ≤ G ∧ e ∈ c.edges ∧
      (∀ u, M.degree u ≤ 1) ∧ (∀ u, M.degree u = 0 → u ∈ e) ∧
      (∀ f ∈ c.edges, f ∉ M.edgeSet)) →
    (¬ ∃ I : Finset V, I.Nonempty ∧
      (∀ x ∈ I, ∀ y ∈ I, s(x,y) ∉ c.edges) ∧
      (∀ u : V, u ∉ I → (∃ x ∈ I, s(u,x) ∈ c.edges) →
        ∃ w ∈ I, G.Adj u w ∧ s(u,w) ∉ c.edges)) →
    (∀ (n : ℕ) [NeZero n], ∀ _hn : 3 ≤ n, ∀ e : Fin n ≃ V,
      (∀ x y, s(x,y) ∈ c.edges ↔ ∃ i : Fin n, s(x,y) = s(e i,e (i+1))) →
      (¬ (∀ k : ℕ, ((univ : Finset (Fin n × Fin n)).filter fun p =>
        p.1.val < k ∧ k ≤ p.2.val ∧ G.Adj (e p.1) (e p.2) ∧
        s(e p.1,e p.2) ∉ c.edges).card ≤ 8)) ∧
      ∀ F : SimpleGraph (Fin n), Disjoint (cycleGraph n) F →
        cycleGraph n ⊔ F ≤ SimpleGraph.comap e G →
        ∀ B : Set (Fin n → Fin n), (fun i => i) ∈ B →
        (∀ p ∈ B, ∀ k : ℕ, 1 ≤ k → ∀ hk : k + 2 < n,
          (cycleGraph n ⊔ F).Adj (p ⟨n - 1, by omega⟩) (p ⟨k, by omega⟩) →
          (fun i : Fin n => p ⟨if i.val ≤ k then i.val else n + k - i.val, by split <;> omega⟩) ∈ B) →
        ∃ x, (∀ y, F.Reachable x y →
          y = ⟨n - 1, by omega⟩ ∨ (¬G.Adj (e y) (e 0) ∧ ∃ p ∈ B, p ⟨n - 1, by omega⟩ = y)) ∧
          Odd {y | F.Reachable x y}.ncard) →
    ∃ (w : V) (d : G.Walk w w), IsHamiltonianCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset

theorem main : H1 → H2 →
    OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 G _inst4 _hreg v c
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 G _inst4 _hreg v c hc
  · exact @h2 V _inst1 _inst2 G _inst4 _hreg v c hc

end OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1_H2_R2_H2_R1
