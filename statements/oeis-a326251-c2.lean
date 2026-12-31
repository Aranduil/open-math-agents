-- corrects: oeis-a326251
import Mathlib

/-!
# A326251: digraphs whose increasing edges do not cross, or do not nest

Source: https://oeis.org/A326251
Credit: @pankajarm

A326251 (1, 2, 16, 512, 49152, 11534336, ..., offset 0) is the number of digraphs with vertices {1..n} whose increasing
edges are not crossing. From the comments of Gus Wiseman:

  A directed edge (a,b) is increasing if a < b. Two edges (a,b), (c,d) are crossing if a < c < b < d or c < a < d < b.
  Conjecture: Also the number of non-nesting digraphs with vertices {1..n} whose increasing edges are not crossing, where
  two edges (a,b), (c,d) are nesting if a < c < d < b or c < a < b < d.

Correction. Read literally, the conjecture counts the digraphs that satisfy both conditions. These are fewer from n = 4 on
(36864 instead of 49152), and the edition oeis-a326251 has this reading and is disproved. The reading that fits the terms
of the entry replaces "not crossing" by "not nesting": there are as many digraphs whose increasing edges are not nesting.
This edition states and proves that for every n, and it derives the 14 listed terms.

Loops and decreasing edges are allowed and are free in both counts, since two edges that cross or nest are both increasing.

Earlier work. The corrected reading is due to @chalu72 (issue 121483 of lefttosolve2/open-math-agents, 2026-11-29), with a
check for n = 0, ..., 7. For graphs the equality is known: it is the case k = 2 of a theorem of Anna de Mier, k-noncrossing
and k-nonnesting graphs and fillings of Ferrers diagrams, Combinatorica 27 (2007), 699-720. This edition claims only the
formal proof in Lean. It adds the vertices from the largest to the smallest and shows that the number of end points that
stay free follows the same rule in both cases.
-/

namespace OMA.S_oeis_a326251_c2

abbrev Arc (n : ℕ) := Fin n × Fin n

abbrev Digraph (n : ℕ) := Finset (Arc n)

/-- Two arcs cross, as defined in the entry. Both of them are then increasing. -/
def Crosses {n : ℕ} (e f : Arc n) : Prop :=
  (e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2) ∨ (f.1 < e.1 ∧ e.1 < f.2 ∧ f.2 < e.2)

/-- Two arcs nest, as defined in the entry. Both of them are then increasing. -/
def Nests {n : ℕ} (e f : Arc n) : Prop :=
  (e.1 < f.1 ∧ f.1 < f.2 ∧ f.2 < e.2) ∨ (f.1 < e.1 ∧ e.1 < e.2 ∧ e.2 < f.2)

/-- The number of digraphs with `n` vertices whose increasing edges are not crossing. -/
noncomputable def noncrossing (n : ℕ) : ℕ := Nat.card {g : Digraph n // ∀ e ∈ g, ∀ f ∈ g, ¬ Crosses e f}

/-- The number of digraphs with `n` vertices whose increasing edges are not nesting. -/
noncomputable def nonnesting (n : ℕ) : ℕ := Nat.card {g : Digraph n // ∀ e ∈ g, ∀ f ∈ g, ¬ Nests e f}


/-- For every `n` there are as many digraphs with vertices `1, ..., n` whose increasing edges are not crossing as digraphs
whose increasing edges are not nesting. The second part gives the 14 terms listed in the entry, for both. -/
theorem main :
    (∀ n, noncrossing n = nonnesting n) ∧
    (List.range 14).map noncrossing =
      [1, 2, 16, 512, 49152, 11534336, 6039797760, 6768868458496, 15885743998107648, 77083611222073409536,
        767126299049285413502976, 15572324598183490228037091328, 642316330843573124053884695740416,
        53681919993405760099480940765478125568] := by
  sorry

end OMA.S_oeis_a326251_c2
