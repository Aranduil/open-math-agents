import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R2_H2_R1_H2_R1

-- Reduction LovaszPlummerConjecture.sheehan_conjecture.R2.H2.R1.H2.R1.H2.R1 of step LovaszPlummerConjecture.sheehan_conjecture.R2.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R2_H2_R1_H2_R1_H2_R1

open SimpleGraph Finset LovaszPlummerConjecture
open scoped Classical
open OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R2_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Nonempty V → (∀ u, G.degree u = 4) →
    Odd (Fintype.card V) →
    ∀ (v : V) (c : G.Walk v v), LovaszPlummerConjecture.IsHamiltonianCycle G c →
    ¬ (G \ c.toSubgraph.spanningCoe).Connected →
    (∀ (n : ℕ) [NeZero n] (e : Fin n ≃ V),
      (∀ x y, s(x, y) ∈ c.edges ↔ ∃ i : Fin n, s(x, y) = s(e i, e (i + 1))) →
      ∀ i j : Fin n, G.Adj (e i) (e j) → G.Adj (e (i + 1)) (e (j + 1)) →
        s(e i, e j) ∈ c.edges ∨ s(e (i + 1), e (j + 1)) ∈ c.edges) →
    (∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card ≤ 4 →
      (∃ q : (G \ c.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ S) ∧
      (∃ q : (G \ c.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ Sᶜ)) →
    (¬ ∃ (H' : SimpleGraph V) (a : V), H' ≤ G ∧
      (∀ x y, s(x, y) ∈ c.edges → H'.Adj x y) ∧ (∀ u : V, u ≠ a → Odd (H'.degree u))) →
    ∀ (F : SimpleGraph V) [DecidableRel F.Adj], F ≤ G → (∀ x, F.degree x = 2) →
    (∀ x y, (G \ c.toSubgraph.spanningCoe).Reachable x y → F.Reachable x y) →
    (∀ x (t : Sym2 V), ∃ u w, F.Reachable x u ∧ F.Adj u w ∧
        ¬ c.toSubgraph.spanningCoe.Adj u w ∧ s(u,w) ≠ t) →
    ¬ F.Connected →
    (¬ ∃ (D A : SimpleGraph V), D ≤ F ∧ A ≤ G ∧ (∃ x y, D.Adj x y) ∧
      (∀ x y u w, D.Adj x y → D.Adj u w → F.Reachable x u → s(x,y) = s(u,w)) ∧
      (∀ x y, A.Adj x y → ¬ F.Reachable x y) ∧
      (∀ x, (D.neighborSet x).ncard = (A.neighborSet x).ncard)) →
    ∃ (w : V) (d : G.Walk w w), LovaszPlummerConjecture.IsHamiltonianCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], ¬ Nonempty V → (∀ u, G.degree u = 4) →
    Odd (Fintype.card V) →
    ∀ (v : V) (c : G.Walk v v), LovaszPlummerConjecture.IsHamiltonianCycle G c →
    ¬ (G \ c.toSubgraph.spanningCoe).Connected →
    (∀ (n : ℕ) [NeZero n] (e : Fin n ≃ V),
      (∀ x y, s(x, y) ∈ c.edges ↔ ∃ i : Fin n, s(x, y) = s(e i, e (i + 1))) →
      ∀ i j : Fin n, G.Adj (e i) (e j) → G.Adj (e (i + 1)) (e (j + 1)) →
        s(e i, e j) ∈ c.edges ∨ s(e (i + 1), e (j + 1)) ∈ c.edges) →
    (∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card ≤ 4 →
      (∃ q : (G \ c.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ S) ∧
      (∃ q : (G \ c.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ Sᶜ)) →
    (¬ ∃ (H' : SimpleGraph V) (a : V), H' ≤ G ∧
      (∀ x y, s(x, y) ∈ c.edges → H'.Adj x y) ∧ (∀ u : V, u ≠ a → Odd (H'.degree u))) →
    ∀ (F : SimpleGraph V) [DecidableRel F.Adj], F ≤ G → (∀ x, F.degree x = 2) →
    (∀ x y, (G \ c.toSubgraph.spanningCoe).Reachable x y → F.Reachable x y) →
    (∀ x (t : Sym2 V), ∃ u w, F.Reachable x u ∧ F.Adj u w ∧
        ¬ c.toSubgraph.spanningCoe.Adj u w ∧ s(u,w) ≠ t) →
    ¬ F.Connected →
    (¬ ∃ (D A : SimpleGraph V), D ≤ F ∧ A ≤ G ∧ (∃ x y, D.Adj x y) ∧
      (∀ x y u w, D.Adj x y → D.Adj u w → F.Reachable x u → s(x,y) = s(u,w)) ∧
      (∀ x y, A.Adj x y → ¬ F.Reachable x y) ∧
      (∀ x, (D.neighborSet x).ncard = (A.neighborSet x).ncard)) →
    ∃ (w : V) (d : G.Walk w w), LovaszPlummerConjecture.IsHamiltonianCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset

theorem main : H1 → H2 →
    OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 G _inst4
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 G _inst4 hc
  · exact @h2 V _inst1 _inst2 G _inst4 hc

end OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R2_H2_R1_H2_R1_H2_R1
