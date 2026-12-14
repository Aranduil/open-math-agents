import OMAStatements.S_arxiv_2412_06557

namespace OMA.R_arxiv_2412_06557_R1

open OMA.S_arxiv_2412_06557

def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    ∃ (H : G.Subgraph) (X : Set V),
      (∀ v ∈ H.verts, (H.neighborSet v).ncard = 2) ∧
      X.ncard ≤ (Set.univ ∩ H.verts).ncard ∧
      ∀ (v : V) (p : G.Walk v v), p.IsCycle → (∃ s ∈ (Set.univ : Set V), s ∈ p.support) →
        ∃ x ∈ X, x ∈ p.support

def H2 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V) (S : Set V), S ≠ Set.univ →
    ∃ (H : G.Subgraph) (X : Set V),
      (∀ v ∈ H.verts, (H.neighborSet v).ncard = 2) ∧
      X.ncard ≤ (S ∩ H.verts).ncard ∧
      ∀ (v : V) (p : G.Walk v v), p.IsCycle → (∃ s ∈ S, s ∈ p.support) →
        ∃ x ∈ X, x ∈ p.support

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2412_06557.main := by
  intro huniv hprop V _ G S
  by_cases h : S = Set.univ
  · subst h
    exact huniv V G
  · exact hprop V G S h

end OMA.R_arxiv_2412_06557_R1
