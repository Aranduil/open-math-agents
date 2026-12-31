import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R3

/-! Reduction of step `opg-what-is-the-largest-graph-of-positive-curvature.R2.H3.R2.H1.R3.H3`
(the third hypothesis of the repaired Proposition 3.4 reduction of L. Ghidelli, arXiv:1708.08502v2)
into its three independent conjuncts, each a theorem of a different section of the paper.

The target states its three conjuncts in the abbreviation idiom: `fs`, `cl`, `sz`, `g`, `c` and `S`
are universally quantified together with their defining equations, so `main` begins by rewriting
every abbreviation away (each defining equation is turned into an equation of functions and
substituted), after which the three conjuncts are literally the three hypotheses below, up to the
order of two antecedents in `H2`.  Each of them therefore repeats the preamble of the target -- a
PCC embedding `G` with rotation system `r`, every face of size at least 3, every vertex of positive
curvature -- and quantifies over the pairing `phi` exactly as the target does.  None of the three is
a global statement: they are estimates for a single face, so none needs the Euler equation (the
target does not supply it either, which is why these statements, unlike the already merged ones for
sections 11 and 7, carry no Euler antecedent).

* `H1` = the charge bound for a face of **size 7** (paper section 7, lines 1213-1352, table 7.1;
  constants `c1 = -0.0057`, `c2 = 0.038`, `c3 = 0.012`, `c4 = 0.133`).  A 7-face has no special
  (non-incident) contributors, so the third antecedent is the plain zero clause and the fourth is
  table 7.1 row by row: the support statement (`4`, `8` or `9` must lie in the face vector), the
  exact value `1` on the two rows of the paper's set `A` (the only rows of negative charge), and the
  lower bound `1/2` on the rest.  The `(3,3,4,7)` row carries `1/2` where the paper has `1/4`: this
  is the one deviation from the published constants, recorded in the parent reduction, and it
  repairs the paper's case `B = 0`, `A = 4`, where `1/4` leaves `c(sigma)` below the claimed bound.
  The conclusion `0.0095` is the paper's bound for this class.
* `H2` = the charge bound for a face of **size 19** (paper section 11, lines 1967-2007,
  = Proposition 3.4 (vi)).  A 19-face has no special contributors either; the row clause is the
  paper's pairing for this class -- the support statement (`4` or `5` must be a face size at the
  vertex, since rules `R(3,4,19)`, `R(3,5,19)`, `R(4,4,19)` and `R(4,5,19)` are the only ones that
  fire on a 19-face) and the exact values `1/2`, `1/2`, `1` and `1/4` of those four rules.  Rows and
  zero clause appear in the order of the already merged statement
  `...R2.H3.R2.H1.R1.H3.R1.H1`, from which the body is copied; the target states them the other way
  round, which is why `main` reorders two antecedents here.  The conclusion `0.0065` is the paper's
  bound for this class.
* `H3` = the charge bound for a **pentagon** (paper section 6, lines 1210-1211 and table 6.1,
  = Proposition 3.4 (i)).  A pentagon has no special contributors.  Its rows are the ones with
  nonzero `phi`: `1` on `(4,5,17)` and `(4,5,18)`, `3/4` on `(4,5,19)`, and the two `(3,4,4,5)`
  rows -- rule `R(3,4,4,5)` gives `0` or `1`, and `1` whenever its side condition holds, namely
  that a boundary edge of the pentagon at `v` has an endpoint carrying a face of size 14 to 19.
  The row that excludes every other face vector needs `f(v) = (3,5,a)` with `14 <= a <= 19` as well
  as `4 in f(v)`: a `(3,5,a)` corner with `a >= 20` has positive curvature, so only Table 2.1
  excludes it, and the pairing gives it nothing at the pentagon anyway.  The conclusion `0.002` is
  the paper's bound for this class. -/

namespace OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R3_H3_R1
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

/-- Section 7 of the paper (lines 1213-1352, table 7.1), the charge bound for a face of size 7,
= Proposition 3.4 (ii), with the `(3,3,4,7)` row at `1/2` instead of the published `1/4`.  The
antecedents are: the face has size 7; the pairing is not identically zero on it; only vertices
incident to the face contribute (a 7-face has no special contributors); and table 7.1, row by row --
the support statement that one of `4`, `8`, `9` must be a face size at the vertex, the exact value
`1` on the two rows of the paper's set `A` (the only rows of negative charge), and the lower bound
`1/2` on the rest. -/
def H1 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G →
  ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
  (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
  ∀ (φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (σ : Quot (faceSuccessor r).SameCycle),
    Quot.lift (faceSize r) (faceSize_const r) σ = 7 →
    (∑ᶠ v, φ v (Sum.inl σ)) ≠ 0 →
    (∀ v, (¬ ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      φ v (Sum.inl σ) = 0) →
    (∀ v (m : Multiset ℕ),
      Multiset.map (faceSize r) (Finset.univ.filter fun d : G.Dart => d.fst = v).val = m →
      (∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      (4 ∉ m → 8 ∉ m → 9 ∉ m → φ v (Sum.inl σ) = 0) ∧
      (m = {4, 7, 8} ∨ m = {4, 7, 9} → φ v (Sum.inl σ) = 1) ∧
      (m = {3, 3, 4, 7} → 1 / 2 ≤ φ v (Sum.inl σ)) ∧
      (m = {3, 4, 7} ∨ m = {4, 4, 7} ∨ m = {4, 5, 7} ∨ m = {4, 6, 7} ∨ m = {4, 7, 7} ∨
        m = {3, 7, 8} ∨ m = {3, 7, 9} → 1 / 2 ≤ φ v (Sum.inl σ))) →
    (0.0095 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ)

/-- Section 11 of the paper (lines 1967-2007), the charge bound for a face of size 19,
= Proposition 3.4 (vi).  The antecedents are: the face has size 19; the pairing is not identically
zero on it; the pairing is given by the four rules that fire on a 19-face, with the exact values the
paper assigns them, and vanishes at a vertex having neither a `4` nor a `5` among its face sizes;
and only vertices incident to the face contribute.  Body copied row for row from the merged
`reductions/opg-...R2.H3.R2.H1.R1.H3.R1.lean`, where it is `def H1`, with the Euler antecedent
dropped (the target does not supply it, and section 11 does not use it). -/
def H2 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G →
  ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
  (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
  ∀ (φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (σ : Quot (faceSuccessor r).SameCycle),
    Quot.lift (faceSize r) (faceSize_const r) σ = 19 →
    (∑ᶠ v, φ v (Sum.inl σ)) ≠ 0 →
    (∀ v (m : Multiset ℕ),
      Multiset.map (faceSize r) (Finset.univ.filter fun d : G.Dart => d.fst = v).val = m →
      (∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      (m = {3, 4, 19} → φ v (Sum.inl σ) = 1 / 2) ∧
      (m = {3, 5, 19} → φ v (Sum.inl σ) = 1 / 2) ∧
      (m = {4, 4, 19} → φ v (Sum.inl σ) = 1) ∧
      (m = {4, 5, 19} → φ v (Sum.inl σ) = 1 / 4) ∧
      (4 ∉ m → 5 ∉ m → φ v (Sum.inl σ) = 0)) →
    (∀ v, (¬ ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      φ v (Sum.inl σ) = 0) →
    (0.0065 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ)

/-- Section 6 of the paper (lines 1210-1211 and table 6.1), the charge bound for a pentagon,
= Proposition 3.4 (i).  The antecedents are: the face has size 5; the pairing is not identically
zero on it; only vertices incident to the face contribute (a pentagon has no special contributors);
and table 6.1, row by row -- nothing outside the rows with a `4` at the vertex or a `(3,5,a)` corner
with `14 <= a <= 19`, the exact values `1` on `(4,5,17)` and `(4,5,18)` and `3/4` on `(4,5,19)`, the
two rows of rule `R(3,4,4,5)` (`0` or `1`, and `1` once a boundary edge of the pentagon at `v` has
an endpoint carrying a face of size 14 to 19), and the lower bound `1/2` on everything else that
contributes. -/
def H3 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G →
  ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
  (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
  ∀ (φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (σ : Quot (faceSuccessor r).SameCycle),
    Quot.lift (faceSize r) (faceSize_const r) σ = 5 →
    (∑ᶠ v, φ v (Sum.inl σ)) ≠ 0 →
    (∀ v, (¬ ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      φ v (Sum.inl σ) = 0) →
    (∀ v (m : Multiset ℕ),
      Multiset.map (faceSize r) (Finset.univ.filter fun d : G.Dart => d.fst = v).val = m →
      (∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
      (4 ∉ m → (¬ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) → φ v (Sum.inl σ) = 0) ∧
      (m = {4, 5, 17} ∨ m = {4, 5, 18} → φ v (Sum.inl σ) = 1) ∧
      (m = {4, 5, 19} → φ v (Sum.inl σ) = 3 / 4) ∧
      (m = {3, 4, 4, 5} → φ v (Sum.inl σ) = 0 ∨ φ v (Sum.inl σ) = 1) ∧
      (m = {3, 4, 4, 5} → (∃ d e : G.Dart, Quot.mk (faceSuccessor r).SameCycle d = σ ∧
        (d.fst = v ∧ e.fst = d.snd ∨ d.snd = v ∧ e.fst = d.fst) ∧
        14 ≤ faceSize r e ∧ faceSize r e ≤ 19) → φ v (Sum.inl σ) = 1) ∧
      (m ≠ {4, 5, 17} → m ≠ {4, 5, 18} → m ≠ {4, 5, 19} → m ≠ {3, 4, 4, 5} →
        (4 ∈ m ∨ ∃ a, 14 ≤ a ∧ a ≤ 19 ∧ m = {3, 5, a}) → 1 / 2 ≤ φ v (Sum.inl σ))) →
    (0.002 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ)

theorem main : H1 → H2 → H3 →
    OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R3.H3 := by
  intro h1 h2 h3 n G hG r hrot φ g c fs cl sz S hfs hcl hsz hf3 hpos hg hc hS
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
  refine ⟨h1 G hG r hrot hf3 hpos φ, ?_, h3 G hG r hrot hf3 hpos φ⟩
  intro σ hsize hne hzero hrows
  exact h2 G hG r hrot hf3 hpos φ σ hsize hne hrows hzero

end OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R3_H3_R1
