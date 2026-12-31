import FormalConjectures.ErdosProblems.«617»

/-
Adapted under Apache-2.0 from Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer,
"The balanced colouring conjecture of Erdos and Gyarfas" (https://github.com/H0W4RD-dev/erdos-617-proof),
which builds on Robert Sneiderman's erdos-617-fixed-cases and harfe's fixed-point-theorems-lean4 (MIT).
-/

namespace OMA.R_Erdos617_erdos_617_R5

def H1 : Prop :=
  ∀ (r : ℕ), 3 ≤ r → r < 17 → ∀ {V : Type} [Fintype V] [DecidableEq V],
    Fintype.card V = r ^ 2 + 1 → ∀ coloring : Sym2 V → Fin r,
      ∃ (S : Finset V) (k : Fin r),
        S.card = r + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k

def H2 : Prop :=
  ∀ (r : ℕ), 160 ≤ r → ∀ {V : Type} [Fintype V] [DecidableEq V],
    Fintype.card V = r ^ 2 + 1 → ∀ coloring : Sym2 V → Fin r,
      ∃ (S : Finset V) (k : Fin r),
        S.card = r + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k

def H3 : Prop :=
  ∀ (r : ℕ), 35 ≤ r → r < 160 → ∀ {V : Type} [Fintype V] [DecidableEq V],
    Fintype.card V = r ^ 2 + 1 → ∀ coloring : Sym2 V → Fin r,
      ∃ (S : Finset V) (k : Fin r),
        S.card = r + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k

def H4 : Prop :=
  ∀ (r : ℕ), 17 ≤ r → r < 35 → ∀ {V : Type} [Fintype V] [DecidableEq V],
    Fintype.card V = r ^ 2 + 1 → ∀ coloring : Sym2 V → Fin r,
      ∃ (S : Finset V) (k : Fin r),
        S.card = r + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k

theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos617.erdos_617 := by
  intro h1 h2 h3 h4 r hr V _ _ hV coloring
  by_cases c1 : r < 17
  · exact h1 r hr c1 hV coloring
  by_cases c2 : 160 ≤ r
  · exact h2 r c2 hV coloring
  by_cases c3 : 35 ≤ r
  · exact h3 r c3 (by omega) hV coloring
  exact h4 r (by omega) (by omega) hV coloring

end OMA.R_Erdos617_erdos_617_R5
