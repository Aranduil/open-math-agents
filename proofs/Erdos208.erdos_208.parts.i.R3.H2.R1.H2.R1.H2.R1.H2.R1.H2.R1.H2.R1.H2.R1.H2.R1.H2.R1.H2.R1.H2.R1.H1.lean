import OMAReductions.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-
Erdős 208 (i) — Apache-2.0. Ported and reorganized for Lean 4.33.1.
Short-interval argument adapted from Max Guillabert, max-otc/crx-erdos-208,
Solution.lean, following Granville. The statement and the squarefree sequence
are imported from Formal Conjectures (Copyright 2025 The Formal Conjectures Authors).
Joint radical bound and its dependencies from OpenAI, openai/math, lean/OAI
@ 0a7d702ba75db81ba09de7600adeefcd637588c1, via the rational specialization
used in Peilin Liu's jsp-000737-lean @ 103c3009c4563e483cc3c9ae883917f01f048851
and the shared Erdos873 Lean 4.33.1 port. Arithmetic and tensor lemmas from
lefttosolve2/open-math-agents ABC.abc.variants.quality.R3 @ cdebf15c1181655de010ca6aef6ea326b82de276
(based on openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2).
See the repository LICENSE. Original modules are indicated in the text.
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

theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  by
  intro hm5 hm7 hm8 hm9 hm10 hm11
  letI : Fact OAI.ABC._milestoneProp_5 := ⟨hm5⟩
  letI : Fact OAI.ABC._milestoneProp_7 := ⟨hm7⟩
  letI : Fact OAI.ABC._milestoneProp_8 := ⟨hm8⟩
  letI : Fact OAI.ABC._milestoneProp_9 := ⟨hm9⟩
  letI : Fact OAI.ABC._milestoneProp_10 := ⟨hm10⟩
  letI : Fact OAI.ABC._milestoneProp_11 := ⟨hm11⟩
  exact OAI.NumberTheory.ABC.HeightPrice.exists_price
