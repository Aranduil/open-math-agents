import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R2

-- Reduction LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R2.H2.R1 of step LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R2.H2
-- Credit: @adavidzh


namespace OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R2_H2_R1

open Classical LovaszPlummerConjecture
open OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Nonempty V → 5 ≤ Fintype.card V → Odd (Fintype.card V) → (∀ u, G.degree u = 4) →
    ∀ (v : V) (c : G.Walk v v), IsHamiltonianCycle G c →
      (¬ ∃ (M : SimpleGraph V) (e : Sym2 V),
        M ≤ G ∧ e ∈ c.edges ∧ (∀ u, M.degree u ≤ 1) ∧
          (∀ u, M.degree u = 0 → u ∈ e) ∧ (∀ f ∈ c.edges, f ∉ M.edgeSet)) →
      ∃ (w : V) (c' : G.Walk w w), IsHamiltonianCycle G c' ∧
        c'.edges.toFinset ≠ c.edges.toFinset

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], ¬ Nonempty V → 5 ≤ Fintype.card V → Odd (Fintype.card V) → (∀ u, G.degree u = 4) →
    ∀ (v : V) (c : G.Walk v v), IsHamiltonianCycle G c →
      (¬ ∃ (M : SimpleGraph V) (e : Sym2 V),
        M ≤ G ∧ e ∈ c.edges ∧ (∀ u, M.degree u ≤ 1) ∧
          (∀ u, M.degree u = 0 → u ∈ e) ∧ (∀ f ∈ c.edges, f ∉ M.edgeSet)) →
      ∃ (w : V) (c' : G.Walk w w), IsHamiltonianCycle G c' ∧
        c'.edges.toFinset ≠ c.edges.toFinset

theorem main : H1 → H2 →
    OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 G _inst4
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 G _inst4 hc
  · exact @h2 V _inst1 _inst2 G _inst4 hc

end OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R2_H2_R1
