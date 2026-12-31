import OMAReductions.R_arxiv_2004_08528_R1_H2_R1_H2_R1

/-!
Bisect H1 at d = 150.
-/

namespace OMA.R_arxiv_2004_08528_R1_H2_R1_H2_R1_H1_R1

open SimpleGraph OMA.S_arxiv_2004_08528
open Finset

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 150 → 5 ≤ d → ∀ H : SimpleGraph (Fin (d+1)),
    IsPlanar H → IsThreeDegenerate H →
    (∀ K : SimpleGraph (Fin (d+1)), H ≤ K → IsThreeDegenerate K → K = H) →
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
    (∀ v : V, d ≤ (G.neighborSet v).ncard) →
    (¬ ∃ f : Fin (d+1) ↪ V, ∀ a b, H.Adj a b → G.Adj (f a) (f b)) →
    ContainsSubdivision G H

def H2 : Prop :=
  ∀ d : ℕ, 150 < d → d ≤ 300 → 5 ≤ d → ∀ H : SimpleGraph (Fin (d+1)),
    IsPlanar H → IsThreeDegenerate H →
    (∀ K : SimpleGraph (Fin (d+1)), H ≤ K → IsThreeDegenerate K → K = H) →
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
    (∀ v : V, d ≤ (G.neighborSet v).ncard) →
    (¬ ∃ f : Fin (d+1) ↪ V, ∀ a b, H.Adj a b → G.Adj (f a) (f b)) →
    ContainsSubdivision G H

theorem main : H1 → H2 → OMA.R_arxiv_2004_08528_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 d hhi
  by_cases h : d ≤ 150
  · exact h1 d h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2004_08528_R1_H2_R1_H2_R1_H1_R1
