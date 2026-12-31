import OMAReductions.R_RudinsConjecture_rudins_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ABC, license Apache-2.0).
本文件沿用 lefttosolve2/open-math-agents 中 ABC.abc.variants.quality.R3
的 Lean 4.33.1 移植（785dde291b8c958ee75e4fef8d299ea76f9f081a）。
调整了模块路径与结论，仅取 Rudin 估计需要的指数 5/4。
-/

namespace OAI.NumberTheory.ABC.HeightPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open IntermediateField in
theorem exists_price [Fact OAI.ABC._milestoneProp_5] [Fact OAI.ABC._milestoneProp_7] [Fact OAI.ABC._milestoneProp_8] [Fact OAI.ABC._milestoneProp_9] [Fact OAI.ABC._milestoneProp_10] [Fact OAI.ABC._milestoneProp_11] : HasPrice := by
  intro K _ _
  let f : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let F := f.fieldRange
  let G := ℚ⟮Complex.I⟯
  let B := F ⊔ G
  have : FiniteDimensional ℚ F := f.equivFieldRange.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ G := adjoin.finiteDimensional ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), by simp⟩
  have : FiniteDimensional ℚ B := by unfold B; infer_instance
  let C := B.toSubfield
  have : NumberField C := show NumberField B from .mk
  have hI : Complex.I ∈ C :=
    (show G ≤ B from le_sup_right) (mem_adjoin_simple_self ℚ Complex.I)
  let i : K →+* C :=
    ((inclusion (show F ≤ B from le_sup_left)).comp f.equivFieldRange.toAlgHom).toRingHom
  obtain ⟨H, ha, htp⟩ := (Fact.out (p := OAI.ABC._milestoneProp_5)) heightObstruction C hI
  have hp : H.ProductFormulaAt (.id C) := Envelope.thermalize H (archOnly_height ha) htp
  exact ⟨H.restrict i, menu (arch_restrict i ha), pf_restrict i hp⟩

end OAI.NumberTheory.ABC.HeightPrice
theorem OMA.solution : OMA.R_RudinsConjecture_rudins_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro hm5 hm7 hm8 hm9 hm10 hm11
  letI : Fact OAI.ABC._milestoneProp_5 := ⟨hm5⟩
  letI : Fact OAI.ABC._milestoneProp_7 := ⟨hm7⟩
  letI : Fact OAI.ABC._milestoneProp_8 := ⟨hm8⟩
  letI : Fact OAI.ABC._milestoneProp_9 := ⟨hm9⟩
  letI : Fact OAI.ABC._milestoneProp_10 := ⟨hm10⟩
  letI : Fact OAI.ABC._milestoneProp_11 := ⟨hm11⟩
  exact OAI.NumberTheory.ABC.HeightPrice.exists_price
