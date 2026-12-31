import OMAStatements.S_mo_294393
import Mathlib

open OMA.S_mo_294393 in
theorem OMA.solution : type_of% @OMA.S_mo_294393.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ a x y z w
    simp only [sylvesterCubic, swap01, swap12, swap23, swap34]
    and_intros <;> ring
  · intro R _ t a
    and_intros <;>
      simp only [I8, I16, I24, I32, I40, I100, sigma1, sigma2, sigma3, sigma4, sigma5,
        vandermonde5, SylvesterCoeffs.smul] <;> ring
  · intro R _
    and_intros <;> intro a <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, (congrArg (· ^ 2) ?_).trans (neg_sq _)⟩ <;>
      simp only [I8, I16, I24, I32, I40, I100, sigma1, sigma2, sigma3, sigma4, sigma5,
        vandermonde5, swap01, swap12, swap23, swap34] <;> ring
  · intro R _ a
    exact ⟨rfl, rfl, rfl, rfl, by unfold I8 I24 I40; ring⟩
  · intro K _ h s v8 v16 v24 v32 hs
    refine ⟨(v16 / s ^ 3, v32 / s ^ 6, ((v24 / s ^ 4) ^ 2 - v8) / (2 * 2 * s), v24 / s ^ 4), ?_, ?_⟩
    · simp [salmonPrimary, hs]
      field_simp
      ring
    · rintro ⟨a, b, c, d⟩ he
      simp only [salmonPrimary, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := he
      simp [hs]
      field_simp
      ring
  · intro K _ a
    simp [I100, vandermonde5, AllDistinct5, sub_ne_zero, and_assoc]
  · intro R _
    norm_num [I8, I16, I24, I32, I40, I100, sigma1, sigma2, sigma3, sigma4, sigma5, vandermonde5]
