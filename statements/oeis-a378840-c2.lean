-- corrects: oeis-a378840
import Mathlib

/-!
# A378840: the generating function is B^3, with B the generating function of A260332

Source: https://oeis.org/A378840 (OEIS Foundation, CC BY-SA 4.0).

A378840 has g.f. A(x) with A(x) = (1 + x A(x)^(4/3) (1 + A(x)^(1/3)))^3. The entry's
conjecture: the g.f. is B(x)^3, where B(x) is the g.f. of A260332. A260332(n) is the number
of labelings of n diamond-shaped posets with 4 vertices per diamond (e1 < e2, e1 < e3,
e2 < e4, e3 < e4) whose labels follow the poset relations and whose reading permutation
(labels read diamond by diamond, each by levels left to right from the least element) avoids
231 in the classical sense. The parent statement replaced A260332 by the functional equation
B = 1 + x B^4 + x B^5, which is the unproved part (Peter Bala's 2023 conjecture in A260332);
the community review flagged this. This edition keeps the combinatorial definition.
The site's problem text is the entry's sentence: Conjecture: g.f.: B(x)^3, where B(x) is the g.f. of A260332.
The last part states exactly that; the first two parts are added (the functional equation,
which is the step the proof rests on, and a check that the hypotheses can be met).

Formalization notes:
* The definitions `Before`, `FollowsDiamonds`, `Avoids231` and `A260332` are the corrected
  statement proposed by @Volkopat in review issues 163451 (A365847) and 163452 (A378840),
  unchanged: a labeling is a bijection from the 4n vertices `Fin n × Fin 4` (diamond
  k, vertex i; vertex 0 is the least element, 1 and 2 the middle level, 3 the top) to the labels
  `Fin (4 * n)`, and the reading order is the lexicographic order `Before`.
* `B260332` is the ordinary generating function of A260332 in ℚ⟦X⟧.
* The first part is the functional equation B = 1 + x B^4 + x B^5 (the form recorded by
  Gaurang Kumar in A260332). The second part says that A = B^3 with cube root C = B (constant term
  1) solves the parent's encoding of the defining equation (so the hypotheses of the last part are
  satisfiable). The last part is the entry's conjecture with the parent's encoding: A(x)^(1/3)
  is a series C with C^3 = A and constant term 1, and A = (1 + x C^4 (1 + C))^3; every such A
  equals B^3.

Earlier work: the parent statement and its merged proof are from pull request 30543
(@rexmhall09); that proof is reused for the last part. The recurrence for A260332 is
Theorem 4 of M. Paukner, L. Pepin, M. Riehl and J. Wieser, Pattern avoidance in
task-precedence posets, arXiv:1511.00080 (2015). Written proofs of the functional equation:
Lien-Hung Su, Formal Reversion, Diamond Avoidance, and Binary Support Laws, Zenodo doi
10.5281/zenodo.24082558 (2026-11-09; Theorem 3.1, from the recurrence of Paukner et al.; the
paper names A365847, not A378840), and Gaurang Kumar, Zenodo doi 10.5281/zenodo.24662423
(2026-11-29), Theorem 2, by a maximum decomposition. A378840 itself cites Kumar's equation
for the conjecture (Seiichi Manyama, 2026-12-20). The Lean proof follows Kumar's maximum
decomposition (the four equations A = 1 + xPA, Q = xPQ + A, U = xPU + Q, P = xP^2 + Q + U are
Kumar's); only the Lean statement and proof are new. @Volkopat's issues note that the equation
appears to follow from Theorem 4 of Paukner et al. and offer no Lean proof. Michael D. Weiner
(2019) and Peter Bala (2023) stated the conjectures.

This edition and the one for oeis-a365847 contain the same combinatorial proof that the g.f.
of A260332 satisfies B = 1 + x B^4 + x B^5; only the final algebraic step differs. Each claim
is equivalent to that equation. @Volkopat (issue 163452) notes that the two stand or fall
together, so they may be better treated as one problem; they are one formalized result. The
result was already published, and only the Lean formalization is claimed here.
-/

namespace OMA.S_oeis_a378840_c2

/-- Lexicographic reading order on the vertices (diamond, vertex). -/
def Before {n : ℕ} (p q : Fin n × Fin 4) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- The labels follow the relations of every diamond. -/
def FollowsDiamonds {n : ℕ} (f : Fin n × Fin 4 ≃ Fin (4 * n)) : Prop :=
  ∀ k : Fin n, f (k, 0) < f (k, 1) ∧ f (k, 0) < f (k, 2) ∧ f (k, 1) < f (k, 3) ∧ f (k, 2) < f (k, 3)

/-- The reading permutation avoids 231. -/
def Avoids231 {n : ℕ} (f : Fin n × Fin 4 ≃ Fin (4 * n)) : Prop :=
  ∀ p q r : Fin n × Fin 4, Before p q → Before q r → ¬ (f r < f p ∧ f p < f q)

/-- A260332(n): labelings of n diamonds following the relations with 231-avoiding reading. -/
noncomputable def A260332 (n : ℕ) : ℕ :=
  Nat.card {f : Fin n × Fin 4 ≃ Fin (4 * n) // FollowsDiamonds f ∧ Avoids231 f}

/-- The generating function of A260332. -/
noncomputable def B260332 : PowerSeries ℚ := PowerSeries.mk fun n => (A260332 n : ℚ)

theorem main :
    B260332 = 1 + PowerSeries.X * B260332 ^ 4 + PowerSeries.X * B260332 ^ 5 ∧
    (PowerSeries.coeff 0 B260332 = 1 ∧
      B260332 ^ 3 = (1 + PowerSeries.X * B260332 ^ 4 * (1 + B260332)) ^ 3) ∧
    ∀ A C : PowerSeries ℚ,
      A = C ^ 3 →
      PowerSeries.coeff 0 C = 1 →
      A = (1 + PowerSeries.X * C ^ 4 * (1 + C)) ^ 3 →
      A = B260332 ^ 3 := by
  sorry

end OMA.S_oeis_a378840_c2
