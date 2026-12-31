import OMAReductions.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1_H2_R1

/-!
Bisect H1 at r = 150.
-/

namespace OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1_H2_R1_H1_R1

open OMA.S_alspach_hamilton_decomposition_abelian_cayley

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 150 → ∀ (d : Fin r → ℕ) [∀ i, NeZero (d i)],
    (∀ i, IsPrimePow (d i)) →
    9 ≤ Fintype.card (∀ i : Fin r, ZMod (d i)) →
    ∀ (S : Finset (∀ i : Fin r, ZMod (d i))),
      (0 : ∀ i : Fin r, ZMod (d i)) ∉ S →
      (∀ s ∈ S, -s ∈ S) →
      S.card = 8 →
      (cayley S).Connected →
      ∃ (u : Fin 4 → (∀ i : Fin r, ZMod (d i)))
        (c : ∀ j, (cayley S).Walk (u j) (u j)),
        (∀ j, (c j).IsHamiltonianCycle) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → ∀ e ∈ (c j₁).edges, e ∉ (c j₂).edges) ∧
        (∀ e ∈ (cayley S).edgeSet, ∃ j, e ∈ (c j).edges)

def H2 : Prop :=
  ∀ r : ℕ, 150 < r → r ≤ 300 → ∀ (d : Fin r → ℕ) [∀ i, NeZero (d i)],
    (∀ i, IsPrimePow (d i)) →
    9 ≤ Fintype.card (∀ i : Fin r, ZMod (d i)) →
    ∀ (S : Finset (∀ i : Fin r, ZMod (d i))),
      (0 : ∀ i : Fin r, ZMod (d i)) ∉ S →
      (∀ s ∈ S, -s ∈ S) →
      S.card = 8 →
      (cayley S).Connected →
      ∃ (u : Fin 4 → (∀ i : Fin r, ZMod (d i)))
        (c : ∀ j, (cayley S).Walk (u j) (u j)),
        (∀ j, (c j).IsHamiltonianCycle) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → ∀ e ∈ (c j₁).edges, e ∉ (c j₂).edges) ∧
        (∀ e ∈ (cayley S).edgeSet, ∃ j, e ∈ (c j).edges)

theorem main : H1 → H2 → OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 r hhi
  by_cases h : r ≤ 150
  · exact h1 r h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1_H2_R1_H1_R1
