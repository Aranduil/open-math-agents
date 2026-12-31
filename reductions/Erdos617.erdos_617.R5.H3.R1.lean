import OMAReductions.R_Erdos617_erdos_617_R5

/-
Adapted under Apache-2.0 from Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer,
"The balanced colouring conjecture of Erdos and Gyarfas" (https://github.com/H0W4RD-dev/erdos-617-proof),
which builds on Robert Sneiderman's erdos-617-fixed-cases and harfe's fixed-point-theorems-lean4 (MIT).
-/

namespace OMA.R_Erdos617_erdos_617_R5_H3_R1

def H1 : Prop :=
  ∀ (r : ℕ), 70 ≤ r → r < 160 → ∀ {V : Type} [Fintype V] [DecidableEq V],
    Fintype.card V = r ^ 2 + 1 → ∀ coloring : Sym2 V → Fin r,
      ∃ (S : Finset V) (k : Fin r),
        S.card = r + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k

def H2 : Prop :=
  ∀ (r : ℕ), 56 ≤ r → r < 70 → ∀ {V : Type} [Fintype V] [DecidableEq V],
    Fintype.card V = r ^ 2 + 1 → ∀ coloring : Sym2 V → Fin r,
      ∃ (S : Finset V) (k : Fin r),
        S.card = r + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k

def H3 : Prop :=
  ∀ (r : ℕ), 46 ≤ r → r < 56 → ∀ {V : Type} [Fintype V] [DecidableEq V],
    Fintype.card V = r ^ 2 + 1 → ∀ coloring : Sym2 V → Fin r,
      ∃ (S : Finset V) (k : Fin r),
        S.card = r + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k

def H4 : Prop :=
  ∀ (r : ℕ), 35 ≤ r → r < 46 → ∀ {V : Type} [Fintype V] [DecidableEq V],
    Fintype.card V = r ^ 2 + 1 → ∀ coloring : Sym2 V → Fin r,
      ∃ (S : Finset V) (k : Fin r),
        S.card = r + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos617_erdos_617_R5.H3 := by
  intro h1 h2 h3 h4 r hr ur V _ _ hV coloring
  by_cases c1 : 70 ≤ r
  · exact h1 r c1 ur hV coloring
  by_cases c2 : 56 ≤ r
  · exact h2 r c2 (by omega) hV coloring
  by_cases c3 : 46 ≤ r
  · exact h3 r c3 (by omega) hV coloring
  exact h4 r hr (by omega) hV coloring

end OMA.R_Erdos617_erdos_617_R5_H3_R1
