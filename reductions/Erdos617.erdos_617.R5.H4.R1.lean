import OMAReductions.R_Erdos617_erdos_617_R5

/-
Adapted under Apache-2.0 from Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer,
"The balanced colouring conjecture of Erdos and Gyarfas" (https://github.com/H0W4RD-dev/erdos-617-proof),
which builds on Robert Sneiderman's erdos-617-fixed-cases and harfe's fixed-point-theorems-lean4 (MIT).
-/

namespace OMA.R_Erdos617_erdos_617_R5_H4_R1

def H1 : Prop :=
  ∀ (r : ℕ), 24 ≤ r → r < 35 → ∀ {V : Type} [Fintype V] [DecidableEq V],
    Fintype.card V = r ^ 2 + 1 → ∀ coloring : Sym2 V → Fin r,
      ∃ (S : Finset V) (k : Fin r),
        S.card = r + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k

def H2 : Prop :=
  ∀ (r : ℕ), 17 ≤ r → r < 24 → ∀ {V : Type} [Fintype V] [DecidableEq V],
    Fintype.card V = r ^ 2 + 1 → ∀ coloring : Sym2 V → Fin r,
      ∃ (S : Finset V) (k : Fin r),
        S.card = r + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k

theorem main : H1 → H2 → OMA.R_Erdos617_erdos_617_R5.H4 := by
  intro h1 h2 r hr ur V _ _ hV coloring
  by_cases c : 24 ≤ r
  · exact h1 r c ur hV coloring
  exact h2 r hr (by omega) hV coloring

end OMA.R_Erdos617_erdos_617_R5_H4_R1
