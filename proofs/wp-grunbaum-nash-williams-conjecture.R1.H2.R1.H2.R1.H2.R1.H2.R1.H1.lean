import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
基于 Qiyuan Gu 的 Grünbaum–Nash-Williams 形式证明。
-- Source: https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/tree/e82b1d1a946eb6dc9b2e9f09ea427e180d38e438/grunbaum-nash-williams/lean
-- Source: https://github.com/lefttosolve2/open-math-agents/tree/2b50d9c72ac9542b4c96b67cf435c977102487cc/reductions
-- Credit: @Folqr (statement), @laurilehtinen (Lean 4.33.1 port in R2).
Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
R1 重新组织依赖，沿几何论证拆分证明。沿圆柱切口粘合生成圈族。
-/

-- === MOD 147: GNW.TorusSpan ===
section
namespace GNW.CMap.TorusCoords
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem exists_spanning_family (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    {A : Finset G.Dart} (hA : ρ.toCMap.IsFamily A) {a : ℤ × ℤ} (ha : a ≠ 0)
    (hcyc : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    {n' : ℕ} (S' : ρ.toCMap.VFCurve n') (hS' : S'.IsSimple)
    (hS'N : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hcross : det (τ.curveCls S') (τ.curveCls S) ≠ 0) :
    ∃ A' : Finset G.Dart, ρ.toCMap.IsFamily A' ∧ (∀ v : ρ.toCMap.Vertex, ∃ d ∈ A', ρ.toCMap.vert d = v) ∧
      τ.cls A' = τ.cls A ∧ (ρ.toCMap.famCycles A').card = (ρ.toCMap.famCycles A).card ∧
      ∀ C ∈ ρ.toCMap.famCycles A', τ.cls C = a := by
  obtain ⟨CA, hpos⟩ := exists_cylArc hT hτ hA S hS hSN S' hS' hS'N hcross
  have hZ : S.cut.IsSphere := cut_isSphere_of_tight hT hτ hA hS hSN
  obtain ⟨CD⟩ := CA.exists_cylDisc hS
  have hMs := ρ.toCMap_isSimple
  obtain ⟨F0, hF0⟩ := CD.exists_linkage hMs hZ hτ hA hSN hpos
  obtain ⟨F, hF, hTu⟩ := (CD.K hMs hZ).lemma1 CD.pairing CD.pairing_noncrossing CD.pairing_leaves F0 hF0
  have hspan := CD.spans h4 hnp ρ hZ F hF hTu
  exact CD.glue hT hMs hS hZ hτ hA ha hcyc hSN hpos F hF hspan
end GNW.CMap.TorusCoords
end

open GNW CMap CMap.TorusCoords SimpleGraph

theorem OMA.solution : OMA.R_wp_grunbaum_nash_williams_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := @GNW.CMap.TorusCoords.exists_spanning_family
