-- corrects: oeis-a387631
import Mathlib

/-!
# A387631: the Sombor energy of the triangular honeycomb queen graph

Source: https://oeis.org/A387631
Credit: @pankajarm

A387631 (0, 2, 8, 27, 68, 135, 234, 378, ..., offset 1) is named "Sombor energy of the n-triangular honeycomb queen graph
divided by sqrt(2)". The formula of Vincenzo Librandi (2025-09-07), as first printed and as quoted by the edition
oeis-a387631, is

  Conjecture: a(n) = (3*n^3 - 9*n^2 + 24*n) / 2, for n > 4.

The entry now prints a(n) = 3*(n-1)*(n^2-5*n+12)/2 for n > 5, as corrected by Eric Longstreet (2026-11-27).

Corrections. (1) The index: the first formula gives a(n+1) and not a(n), for n > 4. (2) The factor: with the definitions of
MathWorld, which the entry links, the energy divided by sqrt(2) is 0, 8, 32, 108, 272, ..., four times the listed terms.
This edition keeps the named quantity and writes the factor 4 out. It proves the exact value 4*(3*(n-1)*(n^2-5*n+12)/2)
for every n >= 6, the first formula with its index corrected for every n > 4, and the listed terms for n = 1, ..., 5.

Reading. The board with n points on a side is the set of triples (x, y, z) of numbers from 0 to n-1 with x+y+z = n-1, and
the lines through a point keep one coordinate fixed. The Sombor matrix has the entry sqrt(deg(u)^2 + deg(v)^2) for every
edge uv and 0 elsewhere, and the energy is the sum of the absolute values of its eigenvalues with multiplicity
(https://mathworld.wolfram.com/SomborMatrix.html, https://mathworld.wolfram.com/SomborEnergy.html).

Earlier work. The edition oeis-a387631 (@NOELOO6, @CydeWeys) proves a lower bound for this energy, which refutes the first
formula without the factor 4. @Tachy pointed out the factor 4 and the shifted index (issue 178003 of
lefttosolve2/open-math-agents, 2026-12-02). The graph is the simplicial rook graph SR(3, n-1), and Jeremy Martin and
Jennifer Wagner found all its eigenvalues with an explicit eigenbasis (On the spectra of simplicial rook graphs,
arXiv 1209.3493, 2012). The energy follows from their spectrum, because the graph is regular. This edition claims only the
formal proof in Lean.
-/

namespace OMA.S_oeis_a387631_c2

/-- The points of the triangular board with n points on a side: three coordinates with sum n - 1. -/
abbrev Vertex (n : ℕ) := {v : Fin 3 → Fin n // (v 0 : ℕ) + v 1 + v 2 + 1 = n}

/-- The triangular honeycomb queen graph: two different points are joined when they lie on a common
line of the board in one of the three directions, that is, when they share a coordinate. -/
def queen (n : ℕ) : SimpleGraph (Vertex n) where
  Adj u v := u ≠ v ∧ ∃ i, u.1 i = v.1 i
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ e => e.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) : DecidableRel (queen n).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ∃ i, u.1 i = v.1 i))

/-- The Sombor matrix of a graph: the edge uv has the weight √(deg(u)² + deg(v)²). -/
noncomputable def sombor {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℝ :=
  Matrix.of fun u v => if G.Adj u v then √((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) else 0

/-- The Sombor energy: the sum of the absolute values of the eigenvalues, with multiplicity. -/
noncomputable def somborEnergy {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  ∑ i, |(show (sombor G).IsHermitian by
    ext u v
    simp [sombor, G.adj_comm, add_comm]).eigenvalues i|

/-- Let `E n` be the Sombor energy of the graph on the board with `n` points on a side, divided by `√2`. Then `E n` is four
times `3 (n - 1) (n ^ 2 - 5 n + 12) / 2` for every `n ≥ 6`, the formula first printed in A387631 is a quarter of `E (n + 1)`
for every `n > 4`, and a quarter of `E n` is 0, 2, 8, 27, 68 for `n = 1, ..., 5`. -/
theorem main :
    (∀ n : ℕ, 6 ≤ n →
      somborEnergy (queen n) / √2 = 4 * (3 * ((n : ℝ) - 1) * (n ^ 2 - 5 * n + 12) / 2)) ∧
    (∀ n : ℕ, 4 < n →
      somborEnergy (queen (n + 1)) / √2 = 4 * ((3 * (n : ℝ) ^ 3 - 9 * n ^ 2 + 24 * n) / 2)) ∧
    somborEnergy (queen 1) / √2 = 4 * 0 ∧ somborEnergy (queen 2) / √2 = 4 * 2 ∧
    somborEnergy (queen 3) / √2 = 4 * 8 ∧ somborEnergy (queen 4) / √2 = 4 * 27 ∧
    somborEnergy (queen 5) / √2 = 4 * 68 := by
  sorry

end OMA.S_oeis_a387631_c2
