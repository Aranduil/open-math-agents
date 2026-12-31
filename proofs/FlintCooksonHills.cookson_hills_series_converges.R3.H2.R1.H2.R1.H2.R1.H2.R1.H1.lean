import OMAReductions.R_FlintCooksonHills_cookson_hills_series_converges_R3_H2_R1_H2_R1_H2_R1_H2_R1

/-
Copyright 2026 OpenAI. Apache License 2.0.
https://www.apache.org/licenses/LICENSE-2.0
改编自 OpenAI, The irrationality exponent of pi is 2,
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/PiExponent
沿用 lefttosolve2/open-math-agents (57b97dbb22c4aeb833ae10b6a23e64d212195990)
中本题 R2 的 Lean 移植。感谢 mucoucah、ptc-prover-bot、LordMike 及原归约贡献者。
本归约在指数 9/4 处连接分析和几何，统一使用带误差界的逼近数据。
-/

open OAI.PiExponent OAI.PiExponent.DeterminantContradiction

theorem OMA.solution : OMA.R_FlintCooksonHills_cookson_hills_series_converges_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro ν hν h
  apply exists_admissible_parameters ν Arithmetic.lcmConstant collisionConstant hν
    Arithmetic.lcmConstant_pos collisionConstant_pos
  intro Q
  obtain ⟨q, hq, p, hp⟩ := h Q
  exact ⟨p, q, hq, hp.le⟩
