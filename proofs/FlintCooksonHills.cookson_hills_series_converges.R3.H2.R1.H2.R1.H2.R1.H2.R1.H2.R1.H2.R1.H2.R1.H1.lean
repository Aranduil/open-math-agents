import OMAReductions.R_FlintCooksonHills_cookson_hills_series_converges_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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
open OAI.PiExponent.AdmissibleMatrixInterpolation OAI.PiExponent.AdmissibleBlowupGeometry Filter

theorem OMA.solution : OMA.R_FlintCooksonHills_cookson_hills_series_converges_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro ν d hpacket L
  obtain ⟨N,hN⟩ := eventually_atTop.mp hpacket
  let n := max N (Nat.ceil (L / ((scale d).radius : ℝ)))
  have hR : (0 : ℝ) < (scale d).radius := by exact_mod_cast (scale d).radius_pos
  have hL : L ≤ (n : ℝ) * (scale d).radius := by
    apply (div_le_iff₀ hR).mp
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right N
      (Nat.ceil (L / ((scale d).radius : ℝ)))))
  exact ⟨(n : ℝ) * (scale d).radius, hL,
    actualMatrix_surjective_of_packetMap d n (hN n (le_max_left _ _))⟩
