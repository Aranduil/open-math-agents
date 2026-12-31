import OMAStatements.S_arxiv_2201_00125_c2
import Mathlib

open scoped BigOperators
open OMA.S_arxiv_2201_00125_c2

namespace Arxiv220100125C2Proof

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma mk_norm_sq (x y : ℝ) :
    ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

private lemma mk_apply_eval (L : E2 →L[ℝ] ℝ) (x y : ℝ) :
    L ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]) =
      x * L ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]) +
      y * L ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]) := by
  have h : (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y] =
      x • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0] +
      y • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1] := by
    ext i
    fin_cases i <;> simp
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

end Arxiv220100125C2Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2201_00125_c2.main) := by
  intro hmain
  let a : Fin 3 → ℝ := ![4, 1, 1]
  let b : Fin 3 → ℝ := ![4, 1, 1]
  let c : Fin 3 → ℝ := ![16, 1, 1]
  have hrhs : ∃ p q r : ℝ, 0 < p ∧ 0 < q ∧ 0 < r ∧
      balanced 2 a p ∧ balanced 2 b q ∧ balanced 2 c r := by
    refine ⟨1 / 2, 1 / 2, 1 / 4, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;>
        simp [a, Fin.sum_univ_three] <;> norm_num
    · intro i
      fin_cases i <;>
        simp [b, Fin.sum_univ_three] <;> norm_num
    · intro i
      fin_cases i <;>
        simp [c, Fin.sum_univ_three] <;> norm_num
  have hpos : ∀ i : Fin 3, 0 < a i ∧ 0 < b i ∧ 0 < c i ∧ c i ≤ a i * b i := by
    intro i; fin_cases i <;> norm_num [a, b, c]
  have hlhs := (hmain ℝ Arxiv220100125C2Proof.E2 3 2
    (by rw [finrank_euclideanSpace_fin]) (by norm_num) (by norm_num) a b c hpos).mpr hrhs
  rcases hlhs with ⟨f, v, c₀, _, htight, hnorms⟩
  have hf0 : ‖f 0‖ = 4 := (hnorms 0).1
  have hv0 : ‖v 0‖ = 4 := (hnorms 0).2.1
  have hf1 : ‖f 1‖ = 1 := (hnorms 1).1
  have hv1 : ‖v 1‖ = 1 := (hnorms 1).2.1
  have hf2 : ‖f 2‖ = 1 := (hnorms 2).1
  have hv2 : ‖v 2‖ = 1 := (hnorms 2).2.1
  let e0 : Arxiv220100125C2Proof.E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let e1 : Arxiv220100125C2Proof.E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
  let α : ℝ := f 0 e0
  let β : ℝ := f 0 e1
  have hnorm_f0_le : ‖f 0‖ ≤ Real.sqrt (α ^ 2 + β ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) ?_
    intro x
    have hx : x = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 0, x 1] := by
      ext i; fin_cases i <;> simp
    have hfx : f 0 x = x 0 * α + x 1 * β := by
      conv_lhs => rw [hx]
      exact Arxiv220100125C2Proof.mk_apply_eval (f 0) (x 0) (x 1)
    have hnx : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      conv_lhs => rw [hx]
      exact Arxiv220100125C2Proof.mk_norm_sq (x 0) (x 1)
    rw [Real.norm_eq_abs, hfx]
    have hsq : |x 0 * α + x 1 * β| ^ 2 ≤ (Real.sqrt (α ^ 2 + β ^ 2) * ‖x‖) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), hnx]
      nlinarith [sq_nonneg (x 0 * β - x 1 * α)]
    have hnn : 0 ≤ Real.sqrt (α ^ 2 + β ^ 2) * ‖x‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith [abs_nonneg (x 0 * α + x 1 * β)]
  have hs_ge4 : 4 ≤ Real.sqrt (α ^ 2 + β ^ 2) := by linarith
  have hsq_ge16 : 16 ≤ α ^ 2 + β ^ 2 := by
    have := Real.sq_sqrt (show 0 ≤ α ^ 2 + β ^ 2 by positivity)
    nlinarith
  -- Step 1: test on nonzero u ∈ ker (f 0) to get |c₀| ≤ 2
  let u : Arxiv220100125C2Proof.E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-β, α]
  have hfu : f 0 u = 0 := by
    rw [Arxiv220100125C2Proof.mk_apply_eval (f 0) (-β) α]
    ring
  have hnu_sq : ‖u‖ ^ 2 = α ^ 2 + β ^ 2 := by
    rw [Arxiv220100125C2Proof.mk_norm_sq (-β) α]; ring
  have hnu_pos : 0 < ‖u‖ := by nlinarith [norm_nonneg u]
  have htu : c₀ • u = (f 1 u) • v 1 + (f 2 u) • v 2 := by
    have := (htight u).symm
    rw [Fin.sum_univ_three, hfu, zero_smul, zero_add] at this
    exact this
  have hc0_le2 : |c₀| ≤ 2 := by
    have h1 : |c₀| * ‖u‖ ≤ ‖(f 1 u) • v 1‖ + ‖(f 2 u) • v 2‖ := by
      have h := norm_add_le ((f 1 u) • v 1) ((f 2 u) • v 2)
      rw [← htu, norm_smul, Real.norm_eq_abs] at h
      exact h
    have h2 : ‖(f 1 u) • v 1‖ ≤ ‖u‖ := by
      rw [norm_smul, hv1, mul_one]
      have := (f 1).le_opNorm u
      rw [hf1, one_mul] at this
      exact this
    have h3 : ‖(f 2 u) • v 2‖ ≤ ‖u‖ := by
      rw [norm_smul, hv2, mul_one]
      have := (f 2).le_opNorm u
      rw [hf2, one_mul] at this
      exact this
    nlinarith
  -- Step 2: test on Riesz vector w = (α, β) to get 4*(α²+β²) ≤ 4*√(α²+β²)
  let w : Arxiv220100125C2Proof.E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![α, β]
  have hfw : f 0 w = α ^ 2 + β ^ 2 := by
    rw [Arxiv220100125C2Proof.mk_apply_eval (f 0) α β]
    ring
  have hnw_sq : ‖w‖ ^ 2 = α ^ 2 + β ^ 2 := Arxiv220100125C2Proof.mk_norm_sq α β
  have hnw : ‖w‖ = Real.sqrt (α ^ 2 + β ^ 2) := by
    rw [← hnw_sq, Real.sqrt_sq (norm_nonneg w)]
  have htw : (f 0 w) • v 0 = c₀ • w - (f 1 w) • v 1 - (f 2 w) • v 2 := by
    have := htight w
    rw [Fin.sum_univ_three] at this
    rw [← this]; abel
  have hlhs_norm : ‖(f 0 w) • v 0‖ = 4 * (α ^ 2 + β ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, hfw, abs_of_nonneg (by positivity), hv0]
    ring
  have hrhs_norm : ‖c₀ • w - (f 1 w) • v 1 - (f 2 w) • v 2‖ ≤ 4 * ‖w‖ := by
    calc ‖c₀ • w - (f 1 w) • v 1 - (f 2 w) • v 2‖
        ≤ ‖c₀ • w - (f 1 w) • v 1‖ + ‖(f 2 w) • v 2‖ := norm_sub_le _ _
      _ ≤ ‖c₀ • w‖ + ‖(f 1 w) • v 1‖ + ‖(f 2 w) • v 2‖ := by
          linarith [norm_sub_le (c₀ • w) ((f 1 w) • v 1)]
      _ ≤ |c₀| * ‖w‖ + ‖w‖ + ‖w‖ := by
          have h0 : ‖c₀ • w‖ = |c₀| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
          have h1 : ‖(f 1 w) • v 1‖ ≤ ‖w‖ := by
            rw [norm_smul, hv1, mul_one]
            have := (f 1).le_opNorm w
            rw [hf1, one_mul] at this
            exact this
          have h2 : ‖(f 2 w) • v 2‖ ≤ ‖w‖ := by
            rw [norm_smul, hv2, mul_one]
            have := (f 2).le_opNorm w
            rw [hf2, one_mul] at this
            exact this
          linarith
      _ ≤ 4 * ‖w‖ := by nlinarith [norm_nonneg w]
  have hbound : 4 * (α ^ 2 + β ^ 2) ≤ 4 * Real.sqrt (α ^ 2 + β ^ 2) := by
    rw [← hlhs_norm, htw, ← hnw]
    exact hrhs_norm
  have hle : α ^ 2 + β ^ 2 ≤ Real.sqrt (α ^ 2 + β ^ 2) := by linarith
  have := Real.sq_sqrt (show 0 ≤ α ^ 2 + β ^ 2 by positivity)
  nlinarith
