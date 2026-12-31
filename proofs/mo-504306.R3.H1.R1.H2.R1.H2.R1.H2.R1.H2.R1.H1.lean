import OMAReductions.R_mo_504306_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
有限障碍定理取自 OpenAI 的 openai/math（Apache-2.0，25d68c071b4859f800ddbe07a3d51f37830104d2）。
采用 lefttosolve2/open-math-agents 中 ABC.abc.variants.lt_constant_mul.R3
的 Lean 4.33.1 移植，保留各阶段的引理和证明，改接对数 Jacobian 界。
出处 https://github.com/lefttosolve2/open-math-agents/tree/c4641b686b0edb2218f8da072b7e1d8c3fa59a88
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
open OAI.NumberTheory.Transcendence.Schanuel
theorem exists_of_heightObstruction (hp : TensorHeight.HeightObstruction)
    (K : Subfield ℂ) [NumberField K] (h : Complex.I ∈ K) :
    ∃ H : ColdPrice K, ArchOnly H ∧ H.tpUpper := by
  obtain ⟨v', ht', hv', hf⟩ := hp K h
  exact ⟨_, archOnly v' ht' hv' hf, tpUpper v' ht' hv'⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
theorem OMA.solution : OMA.R_mo_504306_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.exists_of_heightObstruction
