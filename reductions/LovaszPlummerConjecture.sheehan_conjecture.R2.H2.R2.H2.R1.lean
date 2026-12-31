import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R2_H2_R2

-- Reduction LovaszPlummerConjecture.sheehan_conjecture.R2.H2.R2.H2.R1 of step LovaszPlummerConjecture.sheehan_conjecture.R2.H2.R2.H2
-- Credit: @adavidzh


namespace OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R2_H2_R2_H2_R1

open OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R2_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Nonempty V → 5 ≤ Fintype.card V → Odd (Fintype.card V) → (∀ u, G.degree u = 4) →
    ∀ (v : V) (c : G.Walk v v), LovaszPlummerConjecture.IsHamiltonianCycle G c →
    (∃ x y : V, ¬ (G \ c.toSubgraph.spanningCoe).Reachable x y) →
    (∀ (n : ℕ) [NeZero n] (e : Fin n ≃ V),
      (∀ x y, s(x, y) ∈ c.edges ↔ ∃ i : Fin n, s(x, y) = s(e i, e (i + 1))) →
      ∀ i j : Fin n, G.Adj (e i) (e j) → G.Adj (e (i + 1)) (e (j + 1)) →
        s(e i, e j) ∈ c.edges ∨ s(e (i + 1), e (j + 1)) ∈ c.edges) →
    (∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card ≤ 4 →
      (∃ q : (G \ c.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ S) ∧
      (∃ q : (G \ c.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ Sᶜ)) →
    ∃ (w : V) (d : G.Walk w w), LovaszPlummerConjecture.IsHamiltonianCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], ¬ Nonempty V → 5 ≤ Fintype.card V → Odd (Fintype.card V) → (∀ u, G.degree u = 4) →
    ∀ (v : V) (c : G.Walk v v), LovaszPlummerConjecture.IsHamiltonianCycle G c →
    (∃ x y : V, ¬ (G \ c.toSubgraph.spanningCoe).Reachable x y) →
    (∀ (n : ℕ) [NeZero n] (e : Fin n ≃ V),
      (∀ x y, s(x, y) ∈ c.edges ↔ ∃ i : Fin n, s(x, y) = s(e i, e (i + 1))) →
      ∀ i j : Fin n, G.Adj (e i) (e j) → G.Adj (e (i + 1)) (e (j + 1)) →
        s(e i, e j) ∈ c.edges ∨ s(e (i + 1), e (j + 1)) ∈ c.edges) →
    (∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card ≤ 4 →
      (∃ q : (G \ c.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ S) ∧
      (∃ q : (G \ c.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ Sᶜ)) →
    ∃ (w : V) (d : G.Walk w w), LovaszPlummerConjecture.IsHamiltonianCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset

theorem main : H1 → H2 →
    OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R2_H2_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 G _inst4
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 G _inst4 hc
  · exact @h2 V _inst1 _inst2 G _inst4 hc

end OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R2_H2_R2_H2_R1
