import Mathlib

/-!
# A weak $\lozenge$ principle

Source: https://mathoverflow.net/questions/508654 (Jayde SM)
Credit: @SudoMichel

A sequence `⟨A_α : α < κ⟩` anticipates `B ⊆ κ` when `{α < κ | B ∩ α = A_α}` is stationary, and
`◇(κ, λ)` says that every family of at most `λ` subsets of `κ` is anticipated by a single sequence.
The question asks whether `◇(κ, λ)` must hold (or must fail) for `λ` strictly between `κ` and the
cardinal where it is already decided.

Which range is open. The question first asks about `κ < λ < 2^{<κ}`, and an edit adds
the case `2^{<κ} = κ` and `κ < λ < 2^κ`. In the comments the author settles the first range:
`◇(κ, λ)` fails there, because a bounded subset can only be anticipated by appearing in the
sequence, and the sequence has only `κ` entries
(https://mathoverflow.net/questions/508654#comment1325366_508654).
The same argument refutes `◇(κ, λ)` for every `λ > κ` once `2^{<κ} > κ`, so the remaining case,
which the author writes as `2^{<κ} < λ < 2^κ`, is exactly the edit's: `2^{<κ} = κ < λ < 2^κ`.
That is the range stated below.

Reading. Diamond principles live on an uncountable regular `κ` (stationarity needs uncountable
cofinality), which the question takes for granted; we assume it. Subsets of `κ` are subsets of
`κ.ord.ToType`, the ordinals below `κ`. The entries `A_α` are taken inside `α`: only the
stationary set where `A_α = B ∩ α` matters, so this loses nothing.

What `main` can capture. `main` states the affirmative answer, that `◇(κ, λ)` always holds in
this range. The question is whether ZFC decides `◇(κ, λ)` here; if the answer is that it is
independent, neither `main` nor its negation is provable, and a proof of `¬ main` would show
that it must fail for some such `κ, λ`.
-/

namespace OMA.S_mo_508654

universe u

open Cardinal Set

/-- `◇(κ, λ)`: every family of at most `λ` subsets of `κ` is anticipated by one sequence
`⟨A_α : α < κ⟩`, that is, each member `B` satisfies `B ∩ α = A_α` on a stationary set of `α`. -/
def WeakDiamond (κ lam : Cardinal.{u}) : Prop :=
  ∀ family : Set (Set κ.ord.ToType), Cardinal.mk ↥family ≤ lam →
    ∃ A : κ.ord.ToType → Set κ.ord.ToType,
      (∀ α, A α ⊆ Iio α) ∧
      ∀ B ∈ family, IsStationary {α | B ∩ Iio α = A α}

theorem main : ∀ κ lam : Cardinal.{u}, ℵ₀ < κ → κ.IsRegular →
    (2 : Cardinal.{u}) ^< κ = κ → κ < lam → lam < (2 : Cardinal.{u}) ^ κ →
    WeakDiamond κ lam := by
  sorry

end OMA.S_mo_508654
