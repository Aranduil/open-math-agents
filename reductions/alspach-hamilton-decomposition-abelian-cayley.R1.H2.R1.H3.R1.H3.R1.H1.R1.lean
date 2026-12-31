import OMAReductions.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1_H3_R1_H3_R1

/-!
Bisect H1 at r = 150.
-/

namespace OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1_H3_R1_H3_R1_H1_R1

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
      (∀ j, 5 ≤ j → j ≤ k-5 → ∀ U ⊆ S, (∀ x ∈ U, -x ∈ U) → U.card = 2*j →
        (cayley U).Connected → ¬ (cayley (S \ U)).Connected) →
      (∃ b, 5 ≤ b ∧ b ≤ k-5 ∧ b ≤ max 5 (Nat.log 2 (Fintype.card (∀ i : Fin r, ZMod (d i)))) ∧
        4*(k-b)+2 ≤ Fintype.card (∀ i : Fin r, ZMod (d i)) ∧
        ∃ T ⊆ S, (∀ x ∈ T, -x ∈ T) ∧ T.card = 2*b ∧ (cayley T).Connected ∧
          ∃ H : AddSubgroup (∀ i : Fin r, ZMod (d i)), H ≠ ⊤ ∧ ∀ x ∈ S \ T, x ∈ H) →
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
      (∀ j, 5 ≤ j → j ≤ k-5 → ∀ U ⊆ S, (∀ x ∈ U, -x ∈ U) → U.card = 2*j →
        (cayley U).Connected → ¬ (cayley (S \ U)).Connected) →
      (∃ b, 5 ≤ b ∧ b ≤ k-5 ∧ b ≤ max 5 (Nat.log 2 (Fintype.card (∀ i : Fin r, ZMod (d i)))) ∧
        4*(k-b)+2 ≤ Fintype.card (∀ i : Fin r, ZMod (d i)) ∧
        ∃ T ⊆ S, (∀ x ∈ T, -x ∈ T) ∧ T.card = 2*b ∧ (cayley T).Connected ∧
          ∃ H : AddSubgroup (∀ i : Fin r, ZMod (d i)), H ≠ ⊤ ∧ ∀ x ∈ S \ T, x ∈ H) →
      ∃ (u : Fin k → (∀ i : Fin r, ZMod (d i)))
        (c : ∀ i, (cayley S).Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
        (∀ e ∈ (cayley S).edgeSet, ∃ i, e ∈ (c i).edges)

theorem main : H1 → H2 → OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 r hhi
  by_cases h : r ≤ 150
  · exact h1 r h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1_H3_R1_H3_R1_H1_R1
