import OMAStatements.S_segment_number_three_nontrivial_knots

/-!
The conjecture is a two-sided bound and only one side is open.

Ozawa's paper, the source of this statement, already proves `3 ≤ s K` for every non-trivial
knot, and records `s = 1` for the trivial knot. So `H2` below is a citable theorem rather than
part of the conjecture. What is open is `H1`, the upper bound: that every non-trivial knot
admits a presentation cut into only three segments. The source proves exactly this for the
non-trivial two-bridge knots, so `H1` is known on that class and the open content is everything
beyond it. Splitting the equality this way separates a construction, which is where the
difficulty lies, from a lower bound that is already in the literature.

One subtlety worth recording, since it decides whether the split is sound. `segmentNumber` is an
`sInf` over a set of naturals, and `sInf ∅ = 0` in `ℕ`, so `H1` alone would be satisfied
vacuously by a knot admitting no segment presentation at all. `H2` is what rules that out: `3 ≤
sInf` forces the set to be non-empty. So `H2` carries both Ozawa's lower bound and the existence
of some presentation, and the two hypotheses together genuinely force the equality.
-/

namespace OMA.R_segment_number_three_nontrivial_knots_R1

open OMA.S_segment_number_three_nontrivial_knots

/-- Three segments always suffice. This is the open content: a construction. -/
def H1 : Prop := ∀ K : Polygon, ¬ K.IsTrivial → K.segmentNumber ≤ 3

/-- Three segments are always needed. Proved in the source, and it also rules out the
empty-set reading of the infimum. -/
def H2 : Prop := ∀ K : Polygon, ¬ K.IsTrivial → 3 ≤ K.segmentNumber

theorem main : H1 → H2 →
    type_of% @OMA.S_segment_number_three_nontrivial_knots.main := by
  intro h1 h2 K hK
  exact le_antisymm (h1 K hK) (h2 K hK)

end OMA.R_segment_number_three_nontrivial_knots_R1
