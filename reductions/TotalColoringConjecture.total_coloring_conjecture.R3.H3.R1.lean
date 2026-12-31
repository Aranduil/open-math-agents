import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R3

-- Reduction TotalColoringConjecture.total_coloring_conjecture.R3.H3.R1 of step TotalColoringConjecture.total_coloring_conjecture.R3.H3
-- Credit: @adavidzh


namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_R3_H3_R1

open SimpleGraph Finset
open scoped Classical
open OMA.R_TotalColoringConjecture_total_coloring_conjecture_R3

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Nonempty V → (¬ ∃ q : ℕ, Odd q ∧ Fintype.card V ≤ q ∧ q ≤ G.maxDegree + 2) →
    4 ≤ G.maxDegree →
    let R : V ⊕ G.edgeSet → V ⊕ G.edgeSet → Prop := fun x y =>
      match x, y with
      | .inl u, .inl v => G.Adj u v
      | .inl v, .inr e => v ∈ e.val
      | .inr e, .inl v => v ∈ e.val
      | .inr e, .inr f => e ≠ f ∧ ∃ v, v ∈ e.val ∧ v ∈ f.val
    ∀ S : Finset (V ⊕ G.edgeSet), S.Nonempty →
      (∀ x ∈ S, G.maxDegree + 2 ≤ (S.filter (R x)).card) →
      ∃ c : V ⊕ G.edgeSet → Fin (G.maxDegree + 2), ∀ x ∈ S, ∀ y ∈ S, R x y → c x ≠ c y

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], ¬ Nonempty V → (¬ ∃ q : ℕ, Odd q ∧ Fintype.card V ≤ q ∧ q ≤ G.maxDegree + 2) →
    4 ≤ G.maxDegree →
    let R : V ⊕ G.edgeSet → V ⊕ G.edgeSet → Prop := fun x y =>
      match x, y with
      | .inl u, .inl v => G.Adj u v
      | .inl v, .inr e => v ∈ e.val
      | .inr e, .inl v => v ∈ e.val
      | .inr e, .inr f => e ≠ f ∧ ∃ v, v ∈ e.val ∧ v ∈ f.val
    ∀ S : Finset (V ⊕ G.edgeSet), S.Nonempty →
      (∀ x ∈ S, G.maxDegree + 2 ≤ (S.filter (R x)).card) →
      ∃ c : V ⊕ G.edgeSet → Fin (G.maxDegree + 2), ∀ x ∈ S, ∀ y ∈ S, R x y → c x ≠ c y

theorem main : H1 → H2 →
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_R3.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 G _inst4
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 G _inst4 hc
  · exact @h2 V _inst1 _inst2 G _inst4 hc

end OMA.R_TotalColoringConjecture_total_coloring_conjecture_R3_H3_R1
