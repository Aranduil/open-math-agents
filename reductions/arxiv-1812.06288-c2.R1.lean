import OMAStatements.S_arxiv_1812_06288_c2

/-!
# Reduction of the Chen-Chvatal conjecture for graph metrics

Separates two elementary properties of graph metric lines (containing both
endpoints and symmetry in the defining pair) from the main dichotomy.
-/

namespace OMA.R_arxiv_1812_06288_c2_R1

open OMA.S_arxiv_1812_06288_c2

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (x y : V),
    x ∈ line G x y ∧ y ∈ line G x y

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (x y : V),
    line G x y = line G y x

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    2 ≤ Fintype.card V →
    (∀ x y : V, x ∈ line G x y ∧ y ∈ line G x y) →
    (∀ x y : V, line G x y = line G y x) →
    Fintype.card V ≤ (lines G).ncard ∨ ∃ x y : V, x ≠ y ∧ line G x y = Set.univ

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1812_06288_c2.main := by
  intro h1 h2 h3 V _ G hconn hcard
  exact h3 V G hconn hcard (h1 V G) (h2 V G)

end OMA.R_arxiv_1812_06288_c2_R1
