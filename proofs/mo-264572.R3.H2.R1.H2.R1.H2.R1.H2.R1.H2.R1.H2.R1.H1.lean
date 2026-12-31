import OMAReductions.R_mo_264572_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-
按 Apache-2.0 改编。固定底数估计来自 Yin-Kai Yu,
The base-b irrationality exponent of π is one (arXiv 2612.06532),
https://github.com/YinkaiYu/pi-base-b-irrationality-exponent at d8a209a.
插值理论来自 OpenAI, The irrationality exponent of pi is 2,
https://github.com/openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6.
Lean 4.33.1 的几何引理沿用 lefttosolve2/open-math-agents 中
wp-convergence-of-the-flint-hills-series.R1.H1.R2 的公开实现。
本归约重新组织了依赖，将几何部分推广到逐坐标互异的中心，
用共同底数带来的行列式整除性处理 10 的幂，并比较反正切与取整间距。
-/

open Filter OAI OAI.PiExponent
open PiNormality.RestrictedComparison
open OAI.PiExponent.AdmissibleMatrixInterpolation OAI.PiExponent.AdmissibleBlowupGeometry
open OAI.PiExponent.AdmissibleJetPackets

theorem OMA.solution : OMA.R_mo_264572_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨hdeg, hjet⟩ d
  obtain ⟨N,hN⟩ := hdeg d
  obtain ⟨e⟩ := actualFrame_exists d
  filter_upwards [hjet d, eventually_ge_atTop N] with n hn hnN
  apply packetMap_surjective_of_family d n (sectionPolynomial d n e)
  · intro s
    exact hN n hnN e s
  · exact formalPackets_surjective_of_jetRestriction d n e hn
