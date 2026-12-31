-- corrects: mo-195056
import Mathlib

/-!
# Dividing a singular n-cochain by a nowhere-vanishing 1-cochain

Source: https://mathoverflow.net/questions/195056
Credit: @yhay81 (correcting `mo-195056`).

The question asks whether, for a path-connected Hausdorff space `X`, a real singular 1-cochain
`α ∈ C¹(X, ℝ)`, and a real singular `(1 + n)`-cochain `β ∈ C^{1+n}(X, ℝ)` with `α ⌣ β = 0`,
there exists `γ ∈ Cⁿ(X, ℝ)` with `β = α ⌣ γ`.

What changed relative to `mo-195056`:
- The original edition allowed `α = 0`, giving a degenerate counterexample on a one-point space
  flagged in open review.
- This corrected edition adds the weak nowhere-vanishing hypothesis suggested by Eric Wofsey in
  the comments on MathOverflow #195056: for every `x ∈ X`, there is a singular 1-simplex `γ`
  ending at `x` with `α γ ≠ 0`.
- Under this hypothesis, `α ⌣ β = 0` forces `β = 0`, and in particular `β = α ⌣ 0`.

Conventions:
- `Simplex`, `Cochain`, `front`, `back`, `faceMap`, and `cup` are reused verbatim from
  `mo-195056`.
- The endpoint of a 1-simplex `γ` is its value at the vertex `e₁ = (0, 1) ∈ Δ¹`.

Not covered: the cohomology-level question (where `α ⌣ β = 0` holds in `H*(X, ℝ)` rather than
at the cochain level) and alternative stronger notions of nowhere-vanishing singular 1-cochains.
-/

namespace OMA.S_mo_195056_c2

/-- A singular simplex is a continuous map from the standard real simplex. -/
abbrev Simplex (X : Type*) [TopologicalSpace X] (n : ℕ) :=
  C(↑(stdSimplex ℝ (Fin (n + 1))), X)

/-- Values on singular simplices determine a real cochain by linear extension. -/
abbrev Cochain (X : Type*) [TopologicalSpace X] (n : ℕ) := Simplex X n → ℝ

def front (p q : ℕ) (i : Fin (p + 1)) : Fin (p + q + 1) := ⟨i, by omega⟩
def back (p q : ℕ) (i : Fin (q + 1)) : Fin (p + q + 1) := ⟨p + i, by omega⟩

noncomputable def faceMap {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) :
    Simplex (↑(stdSimplex ℝ (Fin (b + 1)))) a :=
  ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩

/-- The Alexander–Whitney cup product on real singular cochains. -/
noncomputable def cup {X : Type*} [TopologicalSpace X] {p q : ℕ}
    (a : Cochain X p) (b : Cochain X q) : Cochain X (p + q) :=
  fun s => a (s.comp (faceMap (front p q))) * b (s.comp (faceMap (back p q)))

/-- Eric Wofsey's observation: if every point is the endpoint of a 1-simplex on which `α ≠ 0`,
then `α ⌣ β = 0` implies `β = 0` (and hence `β = α ⌣ 0`). -/
theorem main : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [PathConnectedSpace X]
    (n : ℕ) (α : Cochain X 1) (β : Cochain X (1 + n)),
    (∀ x : X, ∃ γ : Simplex X 1,
      γ ⟨fun i : Fin 2 => if i = 1 then (1 : ℝ) else 0,
         ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩⟩ = x ∧
      α γ ≠ 0) →
    cup α β = 0 → β = 0 ∧ ∃ γ : Cochain X n, β = cup α γ := by
  sorry

end OMA.S_mo_195056_c2
