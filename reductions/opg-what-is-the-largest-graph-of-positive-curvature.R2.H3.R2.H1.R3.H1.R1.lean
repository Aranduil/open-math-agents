import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R3

/-! Reduction of step `opg-what-is-the-largest-graph-of-positive-curvature.R2.H3.R2.H1.R3.H1`
(the first hypothesis of the repaired Proposition 3.4 reduction of L. Ghidelli, arXiv:1708.08502v2)
into its three independent conjuncts, each a theorem of a different section of the paper.

The target states its three conjuncts in the abbreviation idiom: `fs`, `cl`, `sz`, `g`, `c` and `S`
are universally quantified together with their defining equations, so `main` begins by rewriting
every abbreviation away (each defining equation is turned into an equation of functions and
substituted), after which the three conjuncts are literally the three hypotheses below.  Each of
them therefore repeats the preamble of the target -- a PCC embedding `G` with rotation system `r`,
the Euler equation, every face of size at least 3, every vertex of positive curvature -- and `H2`,
`H3` also quantify over the pairing `phi` exactly as the target does.

* `H1` = **Theorem 13.1** (paper section 13, lines 2260-2600): no face of a PCC graph has more than
  41 sides.  The body is transcribed character for character from the merged grandparent reduction
  `reductions/opg-...R2.H3.R2.lean`, which carries this statement as its own `def H2`.
* `H2` = the charge bound for the **auxiliary face symbol** (paper section 15, lines 2900-2960,
  = Proposition 3.4 (ix)).  With `Z` the set of vertices of face vector `(5,6,7)` or `(3,3,5,7)`
  the pairing puts `phi(v, inr true) = 1` exactly on `Z`; there `K(v) = 2/210` and the charge is
  `-2/(210*209)` each, so Lemma 15.1 (`card Z <= 210`, from `(2/210)*card Z <= sum of K over Z <=
  sum of K over V = 2`, the Gauss-Bonnet identity that the Euler equation in the preamble yields)
  gives total charge at least `-2/209`.  This is why this conjunct, alone of the three, needs the
  Euler antecedent.
* `H3` = the charge bound for a face of **size 14 to 39, excluding 19** (paper section 10, lines
  1762-1960, tables 10.1 and 10.2; = Proposition 3.4 (v)).  Its first clause is the special-vertex
  catch-all of Lemma 10.1, its second the apex clause of Lemma 10.2 (an edge of `sigma` whose
  opposite face is a triangle both of whose other corners see a face of size 7 to 10 gets
  `0.023 = c0` at the apex of that triangle), and its third is table 10.1 row by row.  The
  conclusion `0.0002` is the paper's bound for this class.

Both `H2` and `H3` are transcribed row for row from the already merged statements of the first
Proposition 3.4 reduction (`...R2.H3.R2.H1.R1.H1.R1.H2` for section 15 and `...R2.H3.R2.H1.R1.H4`
for section 10), whose proofs therefore carry over unchanged. -/

namespace OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R3_H1_R1
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The size of a face is constant along its boundary cycle, so it descends to the quotient.
(The parent reduction proves the same fact privately; the two `Quot.lift` terms are definitionally
equal by proof irrelevance.) -/
private theorem faceSize_const (r : Equiv.Perm G.Dart) (d e : G.Dart)
    (h : (faceSuccessor r).SameCycle d e) : faceSize r d = faceSize r e := by
  unfold faceSize
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x =>
    ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩))

/-- Theorem 13.1 of the paper (section 13, lines 2260-2600): in a graph of positive combinatorial
curvature no face has more than 41 sides.  Body copied character for character from the merged
reduction `reductions/opg-...R2.H3.R2.lean`, where it is `def H2`. -/
def H1 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G →
  ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
  n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
  (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
  ∀ d : G.Dart, faceSize r d ≤ 41


/-- Section 15 of the paper (lines 2900-2960), the charge bound for the auxiliary face symbol
`Sum.inr true`, = Proposition 3.4 (ix).  Given that the pairing is the indicator of the set `Z` of
vertices whose face vector is `(5,6,7)` or `(3,3,5,7)`, and that `Z` is nonempty, the total charge
`sum over v of (K(v) - 2/209) * phi(v, inr true)` is at least `-2/209`.  Lemma 15.1 bounds
`card Z <= 210` by Gauss-Bonnet, which the Euler equation in the preamble supplies.  Body copied
row for row from the merged `reductions/opg-...R2.H3.R2.H1.R1.H1.R1.lean`, where it is `def H2`. -/
def H2 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G →
  ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
  n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
  (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
  ∀ φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ,
  (∀ v (m : Multiset ℕ),
      Multiset.map (faceSize r) (Finset.univ.filter fun d : G.Dart => d.fst = v).val = m →
      (m = {5, 6, 7} ∨ m = {3, 3, 5, 7} → φ v (Sum.inr true) = 1) ∧
      (m ≠ {5, 6, 7} → m ≠ {3, 3, 5, 7} → φ v (Sum.inr true) = 0)) →
    (∑ᶠ v, φ v (Sum.inr true)) ≠ 0 →
    (-2 / 209 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inr true)

/-- Section 10 of the paper (lines 1762-1960, tables 10.1 and 10.2), the charge bound for a face of
size `14 <= N <= 39` with `N /= 19`, = Proposition 3.4 (v).  The antecedents are: the size of the
face; the pairing is not identically zero on it; the special-vertex catch-all of Lemma 10.1 (a
vertex not incident to the face either gets nothing or is charged at least `0.023 = c0`); the apex
clause of Lemma 10.2 (an edge of the face whose opposite face is a triangle both of whose other
corners carry a face of size 7 to 10 charges the apex of that triangle at least `c0`); and table
10.1 row by row -- no contribution without a triangle at the vertex, `1` on the three rows of the
paper's first group, `1/2` on `(3,4,N)` and `(3,5,N)`, and `1` on a `(3,a,N)` corner with
`7 <= a <= 10` whose curvature is positive.  The conclusion `0.0002` is the paper's bound for this
class.  Body copied row for row from the merged `reductions/opg-...R2.H3.R2.H1.R1.lean`, where it
is `def H4`. -/
def H3 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G →
  ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
  n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
  (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
  ∀ (φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (σ : Quot (faceSuccessor r).SameCycle) (N : ℕ), 14 ≤ N → N ≤ 39 → N ≠ 19 →
    Quot.lift (faceSize r) (faceSize_const r) σ = N →
    (∑ᶠ v, φ v (Sum.inl σ)) ≠ 0 →
    (∀ v, (¬ ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      φ v (Sum.inl σ) = 0 ∨ (0.023 : ℚ) ≤ (curvature r v - 2 / 209) * φ v (Sum.inl σ)) →
    (∀ e : G.Dart, Quot.mk (faceSuccessor r).SameCycle e = σ → faceSize r e.symm = 3 →
      (∃ d : G.Dart, d.fst = e.fst ∧ 7 ≤ faceSize r d ∧ faceSize r d ≤ 10) →
      (∃ d : G.Dart, d.fst = e.snd ∧ 7 ≤ faceSize r d ∧ faceSize r d ≤ 10) →
      (0.023 : ℚ) ≤ (curvature r (faceSuccessor r e.symm).snd - 2 / 209) *
        φ (faceSuccessor r e.symm).snd (Sum.inl σ)) →
    (∀ v (m : Multiset ℕ),
      Multiset.map (faceSize r) (Finset.univ.filter fun d : G.Dart => d.fst = v).val = m →
      (∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      (3 ∉ m → φ v (Sum.inl σ) = 0) ∧
      (m = {3, 3, N} ∨ m = {3, 6, N} ∨ m = {3, 3, 3, N} → 1 ≤ φ v (Sum.inl σ)) ∧
      (m = {3, 4, N} ∨ m = {3, 5, N} → 1 / 2 ≤ φ v (Sum.inl σ)) ∧
      (∀ a, 7 ≤ a → a ≤ 10 → m = {3, a, N} → a * N < 6 * (a + N) →
        φ v (Sum.inl σ) = 1)) →
    (0.0002 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ)

theorem main : H1 → H2 → H3 →
    OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R3.H1 := by
  intro h1 h2 h3 n G hG r hrot heuler φ g c fs cl sz S hfs hcl hsz hf3 hpos hg hc hS
  have efs : fs = faceSize r := funext hfs
  have ecl : cl = fun d : G.Dart => Quot.mk (faceSuccessor r).SameCycle d := funext hcl
  have esz : sz = Quot.lift (faceSize r) (faceSize_const r) := by
    funext x
    obtain ⟨d, rfl⟩ := x.exists_rep
    have hd : sz (Quot.mk (faceSuccessor r).SameCycle d) = fs d := by
      rw [← hcl d]; exact hsz d
    rw [hd]
    exact hfs d
  have eg : g = fun v x => φ v (Sum.inl x) := funext fun v => funext fun x => hg v x
  have ec : c = fun v x => (curvature r v - 2 / 209) * φ v (Sum.inl x) := by
    funext v x
    rw [hc v x, hg v x]
  have eS : S = fun v x =>
      ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = x := by
    funext v x
    refine propext ((hS v x).trans ⟨fun hx => ?_, fun hx => ?_⟩)
    · obtain ⟨d, hd, hdx⟩ := hx
      exact ⟨d, hd, by rw [← hcl d]; exact hdx⟩
    · obtain ⟨d, hd, hdx⟩ := hx
      exact ⟨d, hd, by rw [hcl d]; exact hdx⟩
  subst efs
  subst ecl
  subst esz
  subst eg
  subst ec
  subst eS
  exact ⟨h1 G hG r hrot heuler hf3 hpos, h2 G hG r hrot heuler hf3 hpos φ,
    h3 G hG r hrot heuler hf3 hpos φ⟩

end OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R3_H1_R1
