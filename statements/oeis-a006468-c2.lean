-- corrects: oeis-a006468
import Mathlib

/-!
# OEIS A006468: rooted planar maps with 4 faces, n vertices and no isthmus

Source: https://oeis.org/A006468, Number of rooted planar maps with 4 faces and n vertices
and no isthmuses. The entry gives the g.f. -x*(x^3-4*x^2+2*x+5)/(x-1)^7, equivalent to
a(n) = n*(n+1)*(n+2)*(2*n^3+33*n^2+142*n+123)/360, conjectured in Simon Plouffe's Master's
thesis (UQAM, 1992; arXiv:0911.4975), and the line The above conjecture is true by Andrew
Howroyd (2 April 2021), with no proof in the entry. The early terms come from T. R. S. Walsh
and A. B. Lehman, Counting rooted maps by genus III, J. Combin. Theory Ser. B 18 (1975).

The merged statement oeis-a006468 defined a as the closed form itself, so the merged theorem held by
rfl (upstream review issue 128871 by rodrigomirco; the site flags it). This edition counts the
maps. The encoding follows the faithful statement of rodrigomirco's open pull request 126007
(29 November 2026), which checked the values 5, 37 and 150 by enumeration and gave no proof.
Only the Lean proof is claimed here.

Encoding. A map with e edges has the darts Fin (2 * e), a rotation σ whose cycles are the
vertices and a fixed point free involution α whose cycles are the edges, and σ and α generate
a group that is transitive on the darts (the map is connected). The faces are the cycles of
σ * α. A connected map with n vertices and 4 faces is planar exactly when it has n + 2 edges
(Euler), so the darts are Fin (2 * (n + 2)). In a planar map an edge is an isthmus exactly
when the same face lies on both of its sides, that is, when its two darts lie in one cycle of
σ * α. A rooted map has no automorphism but the identity, so each rooted map with 2 * e darts
has exactly (2 * e - 1)! labellings that send its root to a fixed dart, and the number of
rooted maps is the number of labelled maps divided by (2 * e - 1)!.

The theorem gives, for every n (n = 0 included, where both sides are 0), the number of
labelled maps, and with it the number a n of rooted maps.
-/

namespace OMA.S_oeis_a006468_c2

open Equiv

/-- `σ` and `α` define a connected map on the darts `Fin m`. -/
def IsMap {m : ℕ} (σ α : Perm (Fin m)) : Prop :=
  α * α = 1 ∧ (∀ d, α d ≠ d) ∧ ∀ d d' : Fin m, ∃ g ∈ Subgroup.closure {σ, α}, g d = d'

/-- The number of cycles of a permutation, fixed points included. -/
noncomputable def numCycles {m : ℕ} (π : Perm (Fin m)) : ℕ :=
  Nat.card (Quotient (Perm.SameCycle.setoid π))

/-- Some edge has the same face on both sides: its two darts lie in one cycle of `σ * α`. -/
def HasIsthmus {m : ℕ} (σ α : Perm (Fin m)) : Prop :=
  ∃ d, (σ * α).SameCycle d (α d)

/-- Labelled planar maps with `n` vertices, `n + 2` edges, 4 faces and no isthmus. -/
noncomputable def labelled (n : ℕ) : ℕ :=
  Nat.card {p : Perm (Fin (2 * (n + 2))) × Perm (Fin (2 * (n + 2))) //
    IsMap p.1 p.2 ∧ numCycles p.1 = n ∧ numCycles (p.1 * p.2) = 4 ∧ ¬ HasIsthmus p.1 p.2}

/-- The number of rooted planar maps with 4 faces, `n` vertices and no isthmus. -/
noncomputable def a (n : ℕ) : ℕ :=
  labelled n / (2 * (n + 2) - 1).factorial

theorem main : ∀ n : ℕ,
    labelled n = (2 * (n + 2) - 1).factorial *
      (n * (n + 1) * (n + 2) * (2 * n ^ 3 + 33 * n ^ 2 + 142 * n + 123) / 360) ∧
    a n = n * (n + 1) * (n + 2) * (2 * n ^ 3 + 33 * n ^ 2 + 142 * n + 123) / 360 := by
  sorry

end OMA.S_oeis_a006468_c2
