import OMAReductions.R_wp_singular_cardinals_hypothesis_R2_H1_R2

/-!
# Proof of wp-singular-cardinals-hypothesis.R2.H1.R2.H1

The reduction already proves `H1` unconditionally as `escape` by diagonalizing
against initial segments of a cofinal enumeration.
-/

theorem OMA.solution : OMA.R_wp_singular_cardinals_hypothesis_R2_H1_R2.H1 :=
  OMA.R_wp_singular_cardinals_hypothesis_R2_H1_R2.escape
