import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R1_H2_R1_H2_R1

/-!
基于 Qiyuan Gu 的 Grünbaum–Nash-Williams 形式证明。
-- Source: https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/tree/e82b1d1a946eb6dc9b2e9f09ea427e180d38e438/grunbaum-nash-williams/lean
-- Source: https://github.com/lefttosolve2/open-math-agents/tree/2b50d9c72ac9542b4c96b67cf435c977102487cc/reductions
-- Credit: @Folqr (statement), @laurilehtinen (Lean 4.33.1 port in R2).
Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
R1 重新组织依赖，沿几何论证拆分证明。反向后保持零同调边界条件。
-/

-- === MOD 206: GNW.TorusMirrorZero ===
section
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
namespace TorusCoords
theorem ZeroClassBd.mirror {τ : M.TorusCoords} (hZ : τ.ZeroClassBd) : τ.mirror.ZeroClassBd := by
  intro m hm hp
  have hm' : M.BalancedN m := by
    intro v
    have h := hm (M.vertEquiv v)
    have hfil : (Finset.univ.filter fun d => M.reverse.vert d = M.vertEquiv v) =
        Finset.univ.filter fun d => M.vert d = v := by
      apply Finset.filter_congr
      intro d _
      rw [CMap.reverse_vert]
      exact M.vertEquiv.injective.eq_iff
    rw [hfil] at h
    exact h
  have hp' : τ.pairN m = 0 := by
    have h1 := τ.mirror_pairN m
    exact Lattice.mirror.injective ((h1.symm.trans hp).trans (map_zero _).symm)
  obtain ⟨b, hb⟩ := hZ m hm' hp'
  refine ⟨fun f => -b (M.faceEquiv f), fun d => ?_⟩
  show M.flowN m d = -b (M.faceEquiv (M.reverse.face d)) - -b (M.faceEquiv (M.reverse.face (M.α d)))
  rw [CMap.faceEquiv_face, CMap.faceEquiv_face, M.α_α', hb d]
  ring
end TorusCoords
end GNW.CMap
end

open GNW CMap CMap.TorusCoords SimpleGraph

theorem OMA.solution : OMA.R_wp_grunbaum_nash_williams_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ ρ hT τ hτ hZ
  refine ⟨ρ.reverse, ?_, τ.mirror, hτ.mirror, hZ.mirror, famW_mirror τ⟩
  rw [SimpleGraph.RotationSystem.reverse_toCMap]
  exact (CMap.reverse_isTorus_iff ρ.toCMap).2 hT
