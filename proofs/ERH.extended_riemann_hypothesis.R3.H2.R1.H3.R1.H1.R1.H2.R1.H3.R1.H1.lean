import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
import Mathlib.NumberTheory.NumberField.CMField

/-
Classification of totally complex number fields of degree at most 2: every
totally complex number field `L` with `Module.finrank ℚ L ≤ 2` is an imaginary
quadratic field and hence a CM-field. This resolves
`ERH.extended_riemann_hypothesis.R3.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1`.

Author: Xavier Butler (with AI research assistance).
-/

namespace ErhDegLe2NonCmSub2

open NumberField NumberField.InfinitePlace

private lemma isCMField_of_finrank_le_two_of_isTotallyComplex
    (L : Type) [Field L] [NumberField L]
    (hdeg : Module.finrank ℚ L ≤ 2) (hcx : IsTotallyComplex L) :
    IsCMField L := by
  classical
  have hsig : nrRealPlaces L + 2 * nrComplexPlaces L = Module.finrank ℚ L :=
    card_add_two_mul_card_eq_rank L
  have hpos_rank : 0 < Module.finrank ℚ L := Module.finrank_pos
  have hr : nrRealPlaces L = 0 := by
    by_contra hne
    have hpos : 0 < nrRealPlaces L := Nat.pos_of_ne_zero hne
    rcases Fintype.card_pos_iff.mp hpos with ⟨w, hw⟩
    exact (not_isReal_iff_isComplex.mpr (hcx.isComplex w)) hw
  have hfin2 : Module.finrank ℚ L = 2 := by omega
  have : Algebra.IsQuadraticExtension ℚ L := ⟨hfin2⟩
  exact IsCMField.ofCMExtension ℚ L

end ErhDegLe2NonCmSub2

theorem OMA.solution :
    OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro L _ _ _ hdeg hcx hncm
  exact absurd
    (ErhDegLe2NonCmSub2.isCMField_of_finrank_le_two_of_isTotallyComplex L hdeg hcx)
    hncm
