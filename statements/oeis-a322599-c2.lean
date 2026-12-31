-- corrects: oeis-a322599
import Mathlib

/-!
# OEIS A322599: unlabeled rank-3 graded lattices with 4 coatoms and n atoms

Source: https://oeis.org/A322599, "a(n) is the number of unlabeled rank-3 graded lattices with 4 coatoms
and n atoms", with the conjectures of Colin Barker (Dec 19 2018):
G.f.: x*(1 + 3*x + 8*x^2 + 17*x^3 + 21*x^4 + 21*x^5 + 16*x^6 + 7*x^7 + 3*x^8) /
((1 - x)^4*(1 + x)^2*(1 + x^2)*(1 + x + x^2));
a(n) = a(n-1) + a(n-2) - 2*a(n-5) + a(n-8) + a(n-9) - a(n-10) for n>10.

What the parent statement does: `oeis-a322599` defines a(n) by a closed formula and proves that the
formula has this generating function. Lattices do not occur there. Reported by ThomasRbr in issue 116763.

What is stated here: a n is the number of isomorphism classes of lattices on n + 6 points (bottom, top,
4 coatoms, n atoms) with exactly n atoms and 4 coatoms in which every maximal chain has 4 elements, that
is, of graded lattices of rank 3. For these numbers the generating function and the recurrence hold. For
n = 0 there is no such lattice, so a 0 = 0 and the series has no constant term.

Earlier work: the numbers were determined by J. Kohonen, "Counting graded lattices of rank three that
have few coatoms", arXiv 1804.03679 (Theorem 7.5), partly by computer. AmfixXx wrote out a proof from the
lattices by Burnside's lemma in issue 208069 (Dec 6 2026), with a Lean check of the final polynomial
identities; the step from lattices to polynomials is not formalized there, as the issue says.
Matthew-Eucaristo derived the generating function and the recurrence from the lattices by Burnside's
lemma, on paper, with a Lean check of the scaled identities only (Dec 26 2026, commit dee2a42):
https://github.com/Matthew-Eucaristo/math-problems, problems/lattice-layers/README.md, section
"Four coatoms in rank three". Only the Lean proof from the lattices is claimed here.

Credit: @pankajarm
-/

namespace OMA.S_oeis_a322599_c2

open PowerSeries

/-- A set of `N` points without any given order. -/
structure Point (N : ℕ) where
  /-- the number of the point -/
  idx : Fin N

/-- A graded lattice of rank 3 with `c` coatoms and `n` atoms, on `n + c + 2` labeled points. -/
structure RankThreeLattice (c n : ℕ) where
  /-- the lattice order -/
  lattice : Lattice (Point (n + c + 2))
  /-- its least and greatest element -/
  bounded : BoundedOrder (Point (n + c + 2))
  /-- every maximal chain has four elements -/
  graded : ∀ s : Flag (Point (n + c + 2)), (s : Set (Point (n + c + 2))).ncard = 4
  /-- there are `n` atoms -/
  atoms : {x : Point (n + c + 2) | IsAtom x}.ncard = n
  /-- there are `c` coatoms -/
  coatoms : {x : Point (n + c + 2) | IsCoatom x}.ncard = c

/-- Two of these lattices are the same unlabeled lattice when they are isomorphic. -/
def SameUnlabeled {c n : ℕ} (L M : RankThreeLattice c n) : Prop :=
  ∃ e : Point (n + c + 2) ≃ Point (n + c + 2), ∀ x y, M.lattice.le (e x) (e y) ↔ L.lattice.le x y

/-- The terms of A322599: the number of isomorphism classes for 4 coatoms and `n` atoms. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card (Quot (SameUnlabeled (c := 4) (n := n)))

theorem main :
    ((PowerSeries.mk fun n => (a n : ℤ)) *
        ((1 - X) ^ 4 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2)) =
      X * (1 + 3 * X + 8 * X ^ 2 + 17 * X ^ 3 + 21 * X ^ 4 + 21 * X ^ 5 + 16 * X ^ 6 + 7 * X ^ 7
        + 3 * X ^ 8)) ∧
    (∀ n : ℕ, 10 < n → (a n : ℤ) = a (n - 1) + a (n - 2) - 2 * a (n - 5) + a (n - 8) + a (n - 9)
      - a (n - 10)) := by
  sorry

end OMA.S_oeis_a322599_c2
