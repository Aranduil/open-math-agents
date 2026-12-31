import OMAStatements.S_arxiv_2605_10608

/-!
Reduction R1 for `arxiv-2605.10608`.

Splits the Jack Littlewood-Richardson balanced hook-formula conjecture by degree parity:
* `H1`: even degree `n`;
* `H2`: odd degree `n`.
-/

namespace OMA.R_arxiv_2605_10608_R1

open OMA.S_arxiv_2605_10608

/-- Balanced hook formula for multiplicity-one Jack LR coefficients at even degree `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → ∃ T : JackTable n, IsJackTable T ∧
    ∀ a b : YoungDiagram, a.card + b.card ≤ n →
      ∃ g : ShapeCoefficients, IsProductExpansion T a b g ∧
        ∀ c : YoungDiagram, c.card = a.card + b.card →
          SchurMultiplicityOne a b c (g c) → HasBalancedHookFormula a b c (g c)

/-- Balanced hook formula for multiplicity-one Jack LR coefficients at odd degree `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → ∃ T : JackTable n, IsJackTable T ∧
    ∀ a b : YoungDiagram, a.card + b.card ≤ n →
      ∃ g : ShapeCoefficients, IsProductExpansion T a b g ∧
        ∀ c : YoungDiagram, c.card = a.card + b.card →
          SchurMultiplicityOne a b c (g c) → HasBalancedHookFormula a b c (g c)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2605_10608.main := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with hev | hodd
  · exact h1 n hev
  · exact h2 n hodd

end OMA.R_arxiv_2605_10608_R1
