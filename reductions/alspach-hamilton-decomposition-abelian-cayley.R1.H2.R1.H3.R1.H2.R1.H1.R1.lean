import OMAReductions.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1_H3_R1_H2_R1

/-!
Bisect H1 at r = 150.
-/

namespace OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1_H3_R1_H2_R1_H1_R1

open OMA.S_alspach_hamilton_decomposition_abelian_cayley
open OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1
open SimpleGraph Finset

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 150 → ∀ (d : Fin r → ℕ) [∀ i, NeZero (d i)], (∀ i, IsPrimePow (d i)) →
    ∀ (S : Finset (∀ i : Fin r, ZMod (d i))) (k : ℕ),
      10 ≤ k → 2*k+1 ≤ Fintype.card (∀ i : Fin r, ZMod (d i)) →
      0 ∉ S → (∀ x ∈ S, -x ∈ S) → S.card = 2*k → (cayley S).Connected →
      (∃ P ⊆ S, (∀ x ∈ P, -x ∈ P) ∧ P.card = 2 ∧ ¬ (cayley P).Connected) →
      (6 ≤ k → ∀ P ⊆ S, (∀ x ∈ P, -x ∈ P) → P.card = 2 → (cayley P).Connected →
        ¬ (cayley (S \ P)).Connected) →
      2^(k-4) ≤ Fintype.card (∀ i : Fin r, ZMod (d i)) →
      (∀ T ⊆ S, (∀ x ∈ T, -x ∈ T) → T.card = 2*(k-5) → ¬ (cayley T).Connected) →
      ∃ (u : Fin k → (∀ i : Fin r, ZMod (d i)))
        (c : ∀ i, (cayley S).Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
        (∀ e ∈ (cayley S).edgeSet, ∃ i, e ∈ (c i).edges)

def H2 : Prop :=
  ∀ r : ℕ, 150 < r → r ≤ 300 → ∀ (d : Fin r → ℕ) [∀ i, NeZero (d i)], (∀ i, IsPrimePow (d i)) →
    ∀ (S : Finset (∀ i : Fin r, ZMod (d i))) (k : ℕ),
      10 ≤ k → 2*k+1 ≤ Fintype.card (∀ i : Fin r, ZMod (d i)) →
      0 ∉ S → (∀ x ∈ S, -x ∈ S) → S.card = 2*k → (cayley S).Connected →
      (∃ P ⊆ S, (∀ x ∈ P, -x ∈ P) ∧ P.card = 2 ∧ ¬ (cayley P).Connected) →
      (6 ≤ k → ∀ P ⊆ S, (∀ x ∈ P, -x ∈ P) → P.card = 2 → (cayley P).Connected →
        ¬ (cayley (S \ P)).Connected) →
      2^(k-4) ≤ Fintype.card (∀ i : Fin r, ZMod (d i)) →
      (∀ T ⊆ S, (∀ x ∈ T, -x ∈ T) → T.card = 2*(k-5) → ¬ (cayley T).Connected) →
      ∃ (u : Fin k → (∀ i : Fin r, ZMod (d i)))
        (c : ∀ i, (cayley S).Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
        (∀ e ∈ (cayley S).edgeSet, ∃ i, e ∈ (c i).edges)

theorem main : H1 → H2 → OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 r hhi
  by_cases h : r ≤ 150
  · exact h1 r h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1_H3_R1_H2_R1_H1_R1
