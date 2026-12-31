import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R1_H3_R1
import Mathlib.NumberTheory.NumberField.CMField

/-
Classification of number fields of degree at most 2: every number field `K` with
`Module.finrank ℚ K ≤ 2` is either totally real or a CM-field. This resolves
`WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H2.R1.H2.R1.H3.R1.H1`.

Author: Xavier Butler (with AI research assistance).
-/

namespace NfWeakBsdQuadDescNonCmSub2

open NumberField NumberField.InfinitePlace

private lemma isTotallyReal_or_isCMField_of_finrank_le_two
    (K : Type) [Field K] [NumberField K] (hdeg : Module.finrank ℚ K ≤ 2) :
    IsTotallyReal K ∨ IsCMField K := by
  classical
  have hsig : nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K :=
    card_add_two_mul_card_eq_rank K
  by_cases hc : nrComplexPlaces K = 0
  · left
    refine ⟨fun w => ?_⟩
    by_contra hnot
    have hcx : w.IsComplex := not_isReal_iff_isComplex.mp hnot
    have hpos : 0 < nrComplexPlaces K :=
      Fintype.card_pos_iff.mpr ⟨⟨w, hcx⟩⟩
    omega
  · right
    have hr : nrRealPlaces K = 0 := by omega
    have hfin2 : Module.finrank ℚ K = 2 := by omega
    have : IsTotallyComplex K := ⟨fun w => by
      by_contra hnot
      have hrl : w.IsReal := not_isComplex_iff_isReal.mp hnot
      have hpos : 0 < nrRealPlaces K :=
        Fintype.card_pos_iff.mpr ⟨⟨w, hrl⟩⟩
      omega⟩
    have : Algebra.IsQuadraticExtension ℚ K := ⟨hfin2⟩
    exact IsCMField.ofCMExtension ℚ K

end NfWeakBsdQuadDescNonCmSub2

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R1_H3_R1.H1 := by
  intro K F _ _ _ _ _ _ _ _ _ _ E _ hdeg hntr hncm
  rcases NfWeakBsdQuadDescNonCmSub2.isTotallyReal_or_isCMField_of_finrank_le_two K hdeg with
    htr | hcm
  · exact absurd htr hntr
  · exact absurd hcm hncm
