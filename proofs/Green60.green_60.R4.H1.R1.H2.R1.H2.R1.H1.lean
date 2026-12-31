import OMAReductions.R_Green60_green_60_R4_H1_R1_H2_R1_H2_R1

/-!
有限障碍定理取自 OpenAI 的 openai/math（Apache-2.0，25d68c071b4859f800ddbe07a3d51f37830104d2）。
采用 lefttosolve2/open-math-agents 中 ABC.abc.variants.lt_constant_mul.R3
的 Lean 4.33.1 移植，保留各阶段的引理和证明，改接对数 Jacobian 界。
出处 https://github.com/lefttosolve2/open-math-agents/tree/c4641b686b0edb2218f8da072b7e1d8c3fa59a88
-/

namespace OAI.NumberTheory.ABC.Scale
open Real
variable (σ : Scale)
lemma log_N_le : log σ.N ≤ 1001 * σ.n * σ.B := by
  refine (log_ceil_exp_le (mul_nonneg (by positivity) σ.B_pos.le)).trans ?_
  linarith only [σ.one_le_nB]

end OAI.NumberTheory.ABC.Scale
theorem OMA.solution : OMA.R_Green60_green_60_R4_H1_R1_H2_R1_H2_R1.H1 := fun σ => @OAI.NumberTheory.ABC.Scale.log_N_le σ
