import OMAStatements.S_arxiv_2605_12880

namespace OMA.R_arxiv_2605_12880_R1

open OMA.S_arxiv_2605_12880
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, n % 2 = 0 → ∃ R K : PolynomialFamily n, RPolynomials R ∧ KLPolynomials R K ∧
    ∀ (box : ℤ → Cell), InfiniteRibbon box →
      ∀ (outer inner : YoungDiagram), inner ≤ outer →
        ∀ copies lower upper : Fin n → ℤ,
          RibbonDecomposition box (diagramCells outer \ diagramCells inner) copies lower upper →
            ∀ v : Perm n, SchurPositive (fun alphabetSize =>
              immanant K v (fun i j => ribbonEntry box (lower j) (upper i) alphabetSize))

def H2 : Prop :=
  ∀ n : ℕ, n % 2 = 1 → ∃ R K : PolynomialFamily n, RPolynomials R ∧ KLPolynomials R K ∧
    ∀ (box : ℤ → Cell), InfiniteRibbon box →
      ∀ (outer inner : YoungDiagram), inner ≤ outer →
        ∀ copies lower upper : Fin n → ℤ,
          RibbonDecomposition box (diagramCells outer \ diagramCells inner) copies lower upper →
            ∀ v : Perm n, SchurPositive (fun alphabetSize =>
              immanant K v (fun i j => ribbonEntry box (lower j) (upper i) alphabetSize))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2605_12880.main := by
  intro hev hodd n
  by_cases hp : n % 2 = 0
  · exact hev n hp
  · exact hodd n (by omega)

end OMA.R_arxiv_2605_12880_R1
