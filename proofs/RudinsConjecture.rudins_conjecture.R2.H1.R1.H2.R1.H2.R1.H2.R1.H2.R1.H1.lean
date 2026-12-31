import OMAReductions.R_RudinsConjecture_rudins_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ABC, license Apache-2.0).
本文件沿用 lefttosolve2/open-math-agents 中 ABC.abc.variants.quality.R3
的 Lean 4.33.1 移植（785dde291b8c958ee75e4fef8d299ea76f9f081a）。
调整了模块路径与结论，仅取 Rudin 估计需要的指数 5/4。
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
open OAI.NumberTheory.Transcendence.Schanuel
theorem exists_of_heightObstruction (hp : TensorHeight.HeightObstruction)
    (K : Subfield ℂ) [NumberField K] (h : Complex.I ∈ K) :
    ∃ H : ColdPrice K, ArchOnly H ∧ H.tpUpper := by
  obtain ⟨v', ht', hv', hf⟩ := hp K h
  exact ⟨_, archOnly v' ht' hv' hf, tpUpper v' ht' hv'⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
theorem OMA.solution : OMA.R_RudinsConjecture_rudins_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.exists_of_heightObstruction
