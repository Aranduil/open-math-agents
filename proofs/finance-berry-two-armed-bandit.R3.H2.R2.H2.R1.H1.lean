import OMAReductions.R_finance_berry_two_armed_bandit_R3_H2_R2_H2_R1

-- Credit: @iKzN, with OpenAI Codex.
-- Source: the run recursion and run_one of @Magicalliuning in #400524.

open OMA.R_finance_berry_two_armed_bandit_R3_H2_R2 (run_one)
open OMA.R_finance_berry_two_armed_bandit_R3_H2_R2_H2_R1 (unit_weight)

theorem OMA.solution : OMA.R_finance_berry_two_armed_bandit_R3_H2_R2_H2_R1.H1 := by
  intro R z step
  have two (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
      R 2 a b c d =
        max (a/(a+b)*((a+1)/(a+1+b))) (a/(a+b)-(1-a/(a+b))*(c/(c+d))) := by
    rw [step 1 a b c d ha hb hc hd,
        run_one R z step _ _ _ _ (by positivity) hb hc hd,
        run_one R z step _ _ _ _ ha (by positivity) hc hd,
        run_one R z step _ _ _ _ hc hd ha (by positivity),
        mul_max_of_nonneg _ _ (unit_weight ha hb).2.le, mul_zero, add_max, add_zero, max_comm]
    congr 1
    have post : a/(a+b)*((a+1)/(a+1+b)) + (1-a/(a+b))*(a/(a+(b+1))) = a/(a+b) := by
      rw [show a+(b+1)=a+1+b by ring]
      field_simp
      ring
    linarith only [post]
  intro a b c d x y u v ha hb hc hd hx hy hu hv hq hmean hwin hopp
  rw [two a b c d ha hb hc hd, two c d a b hc hd ha hb, two x y u v hx hy hu hv,
      two u v x y hu hv hx hy, ← hq]
  apply sub_le_sub
  · apply max_le_max
    · exact mul_le_mul hmean hwin (by positivity) (by positivity)
    · exact sub_le_sub hmean
        (mul_le_mul_of_nonneg_right (sub_le_sub_left hmean _) (by positivity))
  · apply max_le_max
    · exact mul_le_mul_of_nonneg_left hopp (by positivity)
    · exact sub_le_sub_left (mul_le_mul_of_nonneg_left hmean (unit_weight hc hd).2.le) _
