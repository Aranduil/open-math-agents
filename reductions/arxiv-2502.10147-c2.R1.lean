import OMAStatements.S_arxiv_2502_10147_c2

/-!
# Reduction of the recolouring version of Reed's conjecture

Separates the base cases n <= 1 and the edgeless graph bot from the main
conjecture for graphs with at least 2 vertices and at least one edge.
-/

namespace OMA.R_arxiv_2502_10147_c2_R1

open OMA.S_arxiv_2502_10147_c2

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ), n ≤ 1 → IsRecolorable G k

def H2 : Prop :=
  ∀ (n k : ℕ), IsRecolorable (⊥ : SimpleGraph (Fin n)) k

def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ),
    2 ≤ n → G ≠ ⊥ →
    letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
    G.cliqueNum + 2 * (G.maxDegree + 1) ≤ 3 * k → IsRecolorable G k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2502_10147_c2.main := by
  intro h1 h2 h3 n G k hbound
  by_cases hn : n ≤ 1
  · exact h1 n G k hn
  · by_cases hbot : G = ⊥
    · subst hbot
      exact h2 n k
    · exact h3 n G k (by omega) hbot hbound

end OMA.R_arxiv_2502_10147_c2_R1
