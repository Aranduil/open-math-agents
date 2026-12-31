import OMAStatements.S_opg_seymours_self_minor_conjecture

/-! A finite satisfiability criterion for countable self-minors. Each coordinate
(v,i) has finitely many possible finite connected branch sets. Choices at
successive stages may grow, so vertices of infinite degree are allowed. -/
namespace OMA.R_opg_seymours_self_minor_conjecture_R5
open OMA.S_opg_seymours_self_minor_conjecture

/-- Finite satisfiability of the marked branch constraints gives a self-minor. -/
def H1 : Prop := ∀ (V : Type) (G : SimpleGraph V) (e : V ↪ ℕ),
  (
    let rel (a b : V × ℕ) (s t : Finset V) : Prop :=
      (a.1 = b.1 → a.2 ≤ b.2 → s ⊆ t) ∧
        (a.1 ≠ b.1 → a.2 = b.2 → Disjoint s t) ∧
        (G.Adj a.1 b.1 → a.2 = max (e a.1) (e b.1) → b.2 = a.2 →
          ∃ x ∈ s, ∃ y ∈ t, G.Adj x y)
    let marked (M : V × ℕ → Finset (Finset V)) : Prop :=
      (∃ w, ∀ a, ∀ s ∈ M a, w ∉ s) ∨
        (∃ a : V × ℕ, ∀ s ∈ M a, (s : Set V).Nontrivial) ∨
        ∃ u v x y : V, ∃ i j : ℕ, u ≠ v ∧ ¬G.Adj u v ∧ G.Adj x y ∧
          (∀ s ∈ M (u,i), x ∈ s) ∧ (∀ t ∈ M (v,j), y ∈ t)
    ∃ M : V × ℕ → Finset (Finset V), marked M ∧
        (∀ a, ∀ s ∈ M a, (G.induce (s : Set V)).Connected) ∧
        ∀ F : Finset (V × ℕ), ∃ f : F → Finset V, (∀ a : F, f a ∈ M a) ∧
          ∀ a b : F, rel a b (f a) (f b)
  ) → ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

/-- Find finite lists for which every finite table of constraints is feasible. -/
def H2 : Prop := ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), ∃ e : V ↪ ℕ,
  let rel (a b : V × ℕ) (s t : Finset V) : Prop :=
    (a.1 = b.1 → a.2 ≤ b.2 → s ⊆ t) ∧
      (a.1 ≠ b.1 → a.2 = b.2 → Disjoint s t) ∧
      (G.Adj a.1 b.1 → a.2 = max (e a.1) (e b.1) → b.2 = a.2 →
        ∃ x ∈ s, ∃ y ∈ t, G.Adj x y)
  let marked (M : V × ℕ → Finset (Finset V)) : Prop :=
    (∃ w, ∀ a, ∀ s ∈ M a, w ∉ s) ∨
      (∃ a : V × ℕ, ∀ s ∈ M a, (s : Set V).Nontrivial) ∨
      ∃ u v x y : V, ∃ i j : ℕ, u ≠ v ∧ ¬G.Adj u v ∧ G.Adj x y ∧
        (∀ s ∈ M (u,i), x ∈ s) ∧ (∀ t ∈ M (v,j), y ∈ t)
  ∃ M : V × ℕ → Finset (Finset V), marked M ∧
      (∀ a, ∀ s ∈ M a, (G.induce (s : Set V)).Connected) ∧
      ∀ F : Finset (V × ℕ), ∃ f : F → Finset V, (∀ a : F, f a ∈ M a) ∧
        ∀ a b : F, rel a b (f a) (f b)

theorem main : H1 → H2 → type_of% @OMA.S_opg_seymours_self_minor_conjecture.main := by
  intro h1 h2 V _ _ G
  obtain ⟨e,h⟩ := h2 V G
  exact h1 V G e h

end OMA.R_opg_seymours_self_minor_conjecture_R5
