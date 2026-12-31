-- corrects: oeis-a365847
import Mathlib

/-!
# A365847: the generating function is B^4, with B the generating function of A260332

Source: https://oeis.org/A365847 (OEIS Foundation, CC BY-SA 4.0).

A365847 is the expansion of (1/x) * Series_Reversion(x*(1-x)^4/(1+x)^4). The entry's
conjecture: the g.f. is B(x)^4, where B(x) is the g.f. of A260332. A260332(n) is the number
of labelings of n diamond-shaped posets with 4 vertices per diamond (e1 < e2, e1 < e3,
e2 < e4, e3 < e4) whose labels follow the poset relations and whose reading permutation
(labels read diamond by diamond, each by levels left to right from the least element) avoids
231 in the classical sense. The parent statement replaced A260332 by the functional equation
B = 1 + x B^4 + x B^5, which is the unproved part (Peter Bala's 2023 conjecture in A260332);
the community review flagged this. This edition keeps the combinatorial definition.
The site's problem text is the entry's sentence: Conjecture: g.f.: B^4, where B is the g.f. of A260332.
The last part states exactly that; the first two parts are added (the functional equation,
which is the step the proof rests on, and a check that the hypotheses can be met).

Formalization notes:
* The definitions `Before`, `FollowsDiamonds`, `Avoids231` and `A260332` are the corrected
  statement proposed by @Volkopat in review issue 163451 (companion issue 163452 for
  A378840), unchanged: a labeling is a bijection from the 4n vertices `Fin n × Fin 4` (diamond
  k, vertex i; vertex 0 is the least element, 1 and 2 the middle level, 3 the top) to the labels
  `Fin (4 * n)`, and the reading order is the lexicographic order `Before`.
* `B260332` is the ordinary generating function of A260332 in ℚ⟦X⟧.
* The first part is the functional equation B = 1 + x B^4 + x B^5 (Bala's conjecture 1 in the
  form recorded by Gaurang Kumar in A260332). The second part says that A = B^4 solves the
  equation x A (1 - x A)^4 = x (1 + x A)^4, the parent's form of the reversion
  (so the hypothesis of the last part is satisfiable). The last part is the entry's conjecture
  with the parent's encoding of the reversion: every A with x A (1 - x A)^4 = x (1 + x A)^4
  equals B^4.

Earlier work: the parent statement and its merged proof are from pull request 30567
(@rexmhall09); that proof is reused for the last part. The recurrence for A260332 is
Theorem 4 of M. Paukner, L. Pepin, M. Riehl and J. Wieser, Pattern avoidance in
task-precedence posets, arXiv:1511.00080 (2015). Written proofs: Lien-Hung Su, Formal
Reversion, Diamond Avoidance, and Binary Support Laws, Zenodo doi 10.5281/zenodo.24082558
(2026-11-09, linked in A365847), proves on paper the functional equation (Theorem 3.1, from
the recurrence of Paukner et al.) and the conjecture of A365847 itself (Theorem 3.3); Gaurang
Kumar, Zenodo doi 10.5281/zenodo.24662423 (2026-11-29), Theorem 2, proves the functional
equation by a maximum decomposition. The Lean proof follows Kumar's maximum
decomposition (the four equations A = 1 + xPA, Q = xPQ + A, U = xPU + Q, P = xP^2 + Q + U are
Kumar's); only the Lean statement and proof are new. @Volkopat's issues note that the equation
appears to follow from Theorem 4 of Paukner et al. and offer no Lean proof. Michael D. Weiner
(2019) and Peter Bala (2023) stated the conjectures.

This edition and the one for oeis-a378840 contain the same combinatorial proof that the g.f.
of A260332 satisfies B = 1 + x B^4 + x B^5; only the final algebraic step differs. Each claim
is equivalent to that equation. @Volkopat (issue 163452) notes that the two stand or fall
together, so they may be better treated as one problem; they are one formalized result. The
result was already published, and only the Lean formalization is claimed here.
-/

namespace OMA.S_oeis_a365847_c2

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
    (PowerSeries.X * B260332 ^ 4) * (1 - PowerSeries.X * B260332 ^ 4) ^ 4 =
      PowerSeries.X * (1 + PowerSeries.X * B260332 ^ 4) ^ 4 ∧
    ∀ A : PowerSeries ℚ,
      (PowerSeries.X * A) * (1 - PowerSeries.X * A) ^ 4 =
        PowerSeries.X * (1 + PowerSeries.X * A) ^ 4 →
      A = B260332 ^ 4 := by
  sorry

end OMA.S_oeis_a365847_c2
