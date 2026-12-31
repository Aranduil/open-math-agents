import OMAReductions.R_arxiv_2607_27500_R1_H2_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_arxiv_2607_27500_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 150 → p.Prime → ∀ (G : Type) [Group G] [Finite G],
    ¬ Group.IsNilpotent G →
    ¬ ((∀ E : OMA.S_arxiv_2607_27500.Vertex p G, Nat.card E.1 ≤ p) ∨
      (∀ P Q : Sylow p G, P ≠ Q → P.toSubgroup ⊓ Q.toSubgroup = ⊥)) →
    ContractibleSpace (OMA.S_arxiv_2607_27500.realization p G) →
    ∃ P : Subgroup G, P ≠ ⊥ ∧ P.Normal ∧ IsPGroup p P

def H2 : Prop :=
  ∀ p : ℕ, 150 < p → p ≤ 300 → p.Prime → ∀ (G : Type) [Group G] [Finite G],
    ¬ Group.IsNilpotent G →
    ¬ ((∀ E : OMA.S_arxiv_2607_27500.Vertex p G, Nat.card E.1 ≤ p) ∨
      (∀ P Q : Sylow p G, P ≠ Q → P.toSubgroup ⊓ Q.toSubgroup = ⊥)) →
    ContractibleSpace (OMA.S_arxiv_2607_27500.realization p G) →
    ∃ P : Subgroup G, P ≠ ⊥ ∧ P.Normal ∧ IsPGroup p P

theorem main : H1 → H2 → OMA.R_arxiv_2607_27500_R1_H2_R1.H1 := by
  intro h1 h2 p hhi
  by_cases h : p ≤ 150
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2607_27500_R1_H2_R1_H1_R1
