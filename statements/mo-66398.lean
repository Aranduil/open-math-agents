import Mathlib

/-!
# A weakly Lindelöf determined space without `c₀` that is not weak Asplund

Source: https://mathoverflow.net/questions/66398
Problem: https://lefttosolve.com/p/mo-66398
Credit: @nlhoahiep

Is there a weakly Lindelöf determined Banach space that contains no isomorphic copy of `c₀` and is
not weak Asplund?

Conventions:
* Banach spaces are real.
* `IsWLD X`: the closed unit ball of the dual, with the weak-star topology, is a Corson compact,
  i.e. it embeds in some power `Γ → ℝ` so that every image point has countable support. (The ball
  is weak-star compact, so the image is automatically compact.)
* `ContainsC0 X`: there is a bounded linear map from `c₀ = C₀(ℕ, ℝ)` to `X` that is bounded below.
  By completeness this is the same as a closed subspace isomorphic to `c₀`.
* `IsWeakAsplund X`: every continuous convex function on `X` is Gâteaux differentiable at every
  point of some dense `G_δ` set. The Gâteaux derivative is a continuous linear functional that
  gives all the two-sided directional derivatives.
* `main` states that such a space exists. Its negation answers the question too.
-/

namespace OMA.S_mo_66398

open scoped ZeroAtInfty

variable (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The dual unit ball in the weak-star topology is a Corson compact. -/
def IsWLD : Prop :=
  ∃ (Γ : Type) (e : {φ : WeakDual ℝ X // ‖WeakDual.toStrongDual φ‖ ≤ 1} → Γ → ℝ),
    Topology.IsEmbedding e ∧ ∀ φ, {i | e φ i ≠ 0}.Countable

/-- `X` contains an isomorphic copy of `c₀`. -/
def ContainsC0 : Prop :=
  ∃ (T : C₀(ℕ, ℝ) →L[ℝ] X) (K : NNReal), AntilipschitzWith K T

/-- `X` is weak Asplund. -/
def IsWeakAsplund : Prop :=
  ∀ f : X → ℝ, Continuous f → ConvexOn ℝ Set.univ f →
    ∃ G : Set X, IsGδ G ∧ Dense G ∧
      ∀ x ∈ G, ∃ L : X →L[ℝ] ℝ, ∀ v, HasLineDerivAt ℝ f (L v) x v

/-- There is a weakly Lindelöf determined Banach space without `c₀` that is not weak Asplund. -/
theorem main : ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
    CompleteSpace X ∧ IsWLD X ∧ ¬ ContainsC0 X ∧ ¬ IsWeakAsplund X := by
  sorry

end OMA.S_mo_66398
