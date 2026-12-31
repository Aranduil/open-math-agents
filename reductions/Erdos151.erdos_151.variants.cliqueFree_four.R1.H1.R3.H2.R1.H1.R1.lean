import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R3_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R3_H2_R1_H1_R1

open Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ ∀ v ∈ S, 7 ≤ (S.filter (G.Adj v)).card) →
    (∃ Q, G.IsBigMaximalClique Q ∧ Q.card = 2) →
    (∀ s, Erdos151.H n ≤ s → s ≤ n → ∀ P : Finset (Finset (Fin n) × Finset (Fin n)),
      (∀ p ∈ P, G.IsBigMaximalClique p.1 ∧ G.IsBigMaximalClique p.2) →
      (∀ p ∈ P, (p.1 ∩ p.2).Nonempty) →
      (∀ p ∈ P, (p.1 ∪ p.2).card ≤ s) →
      (∀ Q, G.IsBigMaximalClique Q → ∃ p ∈ P, p.1 ⊆ Q ∨ p.2 ⊆ Q) →
      n.choose s * (s+1-Erdos151.H n) +
        (∑ p ∈ P, (n-(p.1 ∪ p.2).card).choose (s-(p.1 ∪ p.2).card)) ≤
        ∑ p ∈ P, ((n-p.1.card).choose (s-p.1.card) + (n-p.2.card).choose (s-p.2.card))) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ ∀ v ∈ S, 7 ≤ (S.filter (G.Adj v)).card) →
    (∃ Q, G.IsBigMaximalClique Q ∧ Q.card = 2) →
    (∀ s, Erdos151.H n ≤ s → s ≤ n → ∀ P : Finset (Finset (Fin n) × Finset (Fin n)),
      (∀ p ∈ P, G.IsBigMaximalClique p.1 ∧ G.IsBigMaximalClique p.2) →
      (∀ p ∈ P, (p.1 ∩ p.2).Nonempty) →
      (∀ p ∈ P, (p.1 ∪ p.2).card ≤ s) →
      (∀ Q, G.IsBigMaximalClique Q → ∃ p ∈ P, p.1 ⊆ Q ∨ p.2 ⊆ Q) →
      n.choose s * (s+1-Erdos151.H n) +
        (∑ p ∈ P, (n-(p.1 ∪ p.2).card).choose (s-(p.1 ∪ p.2).card)) ≤
        ∑ p ∈ P, ((n-p.1.card).choose (s-p.1.card) + (n-p.2.card).choose (s-p.2.card))) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R3_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R3_H2_R1_H1_R1
