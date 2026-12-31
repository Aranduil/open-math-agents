import Mathlib

/-!
# Question-answer bisimulation
Source: https://mathoverflow.net/questions/32182

We use the transition system as a powerset coalgebra. The answering move is
from the other state, `y` (the displayed `δ x` for that move appears to be
a typo). The relation on labels need not be symmetric; the move in the
opposite direction is tested by symmetry of the state relation.

The witness is itself a coalgebra for the functor `X ↦ Set (L × X)` where
`L` is the set of allowed question-answer pairs. Its first projection is
exact (every question is covered) and the second projection is lax (all
answers are valid moves, but need not exhaust the moves of that state).
For a function `Q₀`, take `Q a b := b = Q₀ a`.
-/
namespace OMA.S_mo_32182

theorem main :
    ∀ {A C : Type} (δ : A → Set (C × A)) (Q : C → C → Prop)
      (R : A → A → Prop), Symmetric R →
      ((∀ ⦃x y⦄, R x y → ∀ ⦃a x'⦄, (a, x') ∈ δ x →
        ∃ b y', (b, y') ∈ δ y ∧ Q a b ∧ R x' y') ↔
      ∃ γ : {p : A × A // R p.1 p.2} →
          Set ({l : C × C // Q l.1 l.2} × {p : A × A // R p.1 p.2}),
        (∀ p, (fun t => (t.1.val.1, t.2.val.1)) '' γ p = δ p.val.1) ∧
        (∀ p, (fun t => (t.1.val.2, t.2.val.2)) '' γ p ⊆ δ p.val.2)) := by
  sorry

end OMA.S_mo_32182
