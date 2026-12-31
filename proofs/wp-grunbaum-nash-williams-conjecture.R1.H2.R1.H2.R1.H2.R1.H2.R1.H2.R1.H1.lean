import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
基于 Qiyuan Gu 的 Grünbaum–Nash-Williams 形式证明。
-- Source: https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/tree/e82b1d1a946eb6dc9b2e9f09ea427e180d38e438/grunbaum-nash-williams/lean
-- Source: https://github.com/lefttosolve2/open-math-agents/tree/2b50d9c72ac9542b4c96b67cf435c977102487cc/reductions
-- Credit: @Folqr (statement), @laurilehtinen (Lean 4.33.1 port in R2).
Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
R1 重新组织依赖，沿几何论证拆分证明。用两个高度函数之差验证折叠所需的距离下界。
-/

-- === MOD 167: GNW.TorusFold ===
section
namespace GNW.CMap.TorusCoords
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem fold_hamiltonian_pos (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    {A B : Finset G.Dart} (hA : ρ.toCMap.IsFamily A) (hB : ρ.toCMap.IsFamily B)
    {a : ℤ × ℤ} (hcyc : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a)
    {k : ℕ} (hk : (ρ.toCMap.famCycles A).card = k) (hk2 : 2 ≤ k)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    {d : ℤ} (hd : τ.cls A - τ.cls B = d • τ.curveCls S) (hd2 : 2 ≤ d)
    {n' : ℕ} (S' : ρ.toCMap.VFCurve n') (hS' : S'.IsSimple)
    (hS'A : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hδ : det (τ.curveCls S') (τ.curveCls S) ≠ 0)
    (hshort : ∀ a₀ : ℤ, 0 ≤ a₀ → a₀ * |det (τ.curveCls S') (τ.curveCls S)| ≤ n' + 1 →
      a₀ ≤ n + 1 - k) :
    G.IsHamiltonian := by
  classical
  have hMs := ρ.toCMap_isSimple
  obtain ⟨CA, hpos, hCA⟩ := exists_cylArc_short hT hτ hA S hS hSA S' hS' hS'A hδ
  have ha0 : (CA.a0 : ℤ) ≤ n + 1 - k := hshort _ (by positivity) hCA
  have hak : CA.a0 + k ≤ n + 1 := by omega
  have hZ : S.cut.IsSphere := cut_isSphere_of_tight hT hτ hA hS hSA
  obtain ⟨CD⟩ := CA.exists_cylDisc hS
  have hKk := CD.Kk_eq hS
  set K := CD.K hMs hZ with hKdef
  obtain ⟨f, c0, -, hfstep, hfgap, -, -⟩ := CD.exists_heightA hMs hZ hτ hA hcyc hSA hpos
  obtain ⟨φ, hφL, hφgap⟩ :=
    CD.heightB_core hMs hZ hτ hS hA hB hSA hSB hd (by omega) hpos f c0 hfstep hfgap
  have hdist : ∀ (i j : ℕ) (hi : i - 1 < K.n) (hj : 2 * CD.Kk + CD.e1 - 1 - j < K.n),
      CA.a0 + 1 ≤ i → i ≤ j → j < CA.a0 + k →
      (j : ℤ) - i + 2 ≤ K.faceDist (K.gap ⟨i - 1, hi⟩) (K.gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩) := by
    intro i j hi hj h1 h2 h3
    have e := hφgap i j hi hj (by omega) (by omega) (by omega) (by omega)
    have hle := hφL.abs_sub_le_faceDist (K.gap ⟨i - 1, hi⟩)
      (K.gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩)
    rw [e] at hle
    have : (j : ℤ) - i + d ≤ |(i : ℤ) - j - d| := by
      rw [abs_sub_comm]; exact le_trans (le_of_eq (by ring)) (le_abs_self _)
    linarith
  exact fold_core h4 hnp ρ hT hτ hA hcyc hk S hS hSA CA hpos CD hZ (s := CA.a0 + 1)
    (e := CA.a0 + k) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hdist
end GNW.CMap.TorusCoords
end

open GNW CMap CMap.TorusCoords SimpleGraph

theorem OMA.solution : OMA.R_wp_grunbaum_nash_williams_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := @GNW.CMap.TorusCoords.fold_hamiltonian_pos
