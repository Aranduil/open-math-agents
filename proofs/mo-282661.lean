import OMAStatements.S_mo_282661
import Mathlib

/-!
Explicit flow y x t = x e^t / sqrt (1 + x^2 (e^(2t) - 1)) of y' = y - y^3.
For c = min (ε/2) (1/4), the map F x = y x 1 + c has a fixed point q in [1, 2] and
a fixed point p in [-1, -1/2] (intermediate value theorem), so the Dirac masses at
p and q are two distinct invariant probability measures.
-/

theorem OMA.solution : type_of% @OMA.S_mo_282661.main := by
  refine ⟨fun x t => x * Real.exp t / Real.sqrt (1 + x^2 * (Real.exp t * Real.exp t - 1)),
    ?_, ?_, ?_⟩
  · intro x
    simp
  · intro x t ht
    have hE1 : 1 ≤ Real.exp t := Real.one_le_exp ht
    have hDpos : 0 < 1 + x^2 * (Real.exp t * Real.exp t - 1) := by
      nlinarith [mul_nonneg (sq_nonneg x) (show (0:ℝ) ≤ Real.exp t * Real.exp t - 1 by nlinarith)]
    have hE := Real.hasDerivAt_exp t
    have hE2 : HasDerivAt (fun y => Real.exp y * Real.exp y)
        (Real.exp t * Real.exp t + Real.exp t * Real.exp t) t := hE.mul hE
    have hD := ((hE2.sub_const 1).const_mul (x^2)).const_add 1
    have hS := hD.sqrt hDpos.ne'
    have hY := (hE.const_mul x).div hS (Real.sqrt_pos.2 hDpos).ne'
    have hs0 : Real.sqrt (1 + x^2 * (Real.exp t * Real.exp t - 1)) ≠ 0 :=
      (Real.sqrt_pos.2 hDpos).ne'
    refine hY.congr_deriv ?_
    field_simp
    ring
  · intro ε hε
    set e := Real.exp 1
    let c := min (ε/2) (1/4 : ℝ)
    have he : 2.7182818283 < e := Real.exp_one_gt_d9
    have hDp (x : ℝ) : 0 < 1 + x^2 * (e * e - 1) :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg x) (by nlinarith))
    have hc0 : 0 < c := lt_min (by linarith) (by norm_num)
    have hc1 : c ≤ 1/4 := min_le_right _ _
    have hcε : c < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let F (x : ℝ) := x * e / Real.sqrt (1 + x^2 * (e * e - 1)) + c
    have hFc : Continuous F :=
      ((continuous_id.mul continuous_const).div (by fun_prop)
        (fun x => (Real.sqrt_pos.2 (hDp x)).ne')).add continuous_const
    have hG : Continuous (fun x => F x - x) := hFc.sub continuous_id
    have hne : 0 < e := by linarith
    have v1 : 0 ≤ F 1 - 1 := by
      dsimp [F]
      rw [show (1:ℝ) + 1^2 * (e * e - 1) = e * e by ring,
        Real.sqrt_mul_self hne.le, one_mul, div_self hne.ne']
      linarith
    have v3 : 0 ≤ F (-1) - (-1) := by
      dsimp [F]
      rw [show (1:ℝ) + (-1)^2 * (e * e - 1) = e * e by ring,
        Real.sqrt_mul_self hne.le, neg_one_mul, neg_div, div_self hne.ne']
      linarith
    have v2 : F 2 - 2 ≤ 0 := by
      dsimp [F]
      have hs0 := Real.sqrt_pos.2 (hDp 2)
      have hle : 8/7 * e ≤ Real.sqrt (1 + 2^2 * (e * e - 1)) := by
        rw [show 8/7 * e = Real.sqrt ((8/7 * e)^2) from
          (Real.sqrt_sq (by positivity)).symm]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have : 2 * e / Real.sqrt (1 + 2^2 * (e * e - 1)) ≤ 7/4 := by
        rw [div_le_iff₀ hs0]
        linarith
      linarith
    have v4 : F (-1/2) - (-1/2) ≤ 0 := by
      dsimp [F]
      have hs0 := Real.sqrt_pos.2 (hDp (-1/2))
      have hle : Real.sqrt (1 + (-1/2)^2 * (e * e - 1)) ≤ 2/3 * e := by
        rw [show 2/3 * e = Real.sqrt ((2/3 * e)^2) from
          (Real.sqrt_sq (by positivity)).symm]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have : (-1/2) * e / Real.sqrt (1 + (-1/2)^2 * (e * e - 1))
          ≤ -3/4 := by
        rw [div_le_iff₀ hs0]
        linarith
      linarith
    obtain ⟨q, hq, hq0⟩ := intermediate_value_Icc' (show (1:ℝ) ≤ 2 by norm_num) hG.continuousOn
      ⟨v2, v1⟩
    obtain ⟨p, hp, hp0⟩ := intermediate_value_Icc' (show (-1:ℝ) ≤ -1/2 by norm_num)
      hG.continuousOn ⟨v4, v3⟩
    beta_reduce at hq0 hp0
    refine ⟨c, hc0, hcε, MeasureTheory.Measure.dirac p,
      MeasureTheory.Measure.dirac q, inferInstance, inferInstance,
      MeasureTheory.dirac_ne_dirac (ne_of_lt (by linarith [hp.2, hq.1])), ?_, ?_⟩
    all_goals
      rw [MeasureTheory.Measure.map_dirac' hFc.measurable]
      congr 1
      linarith
