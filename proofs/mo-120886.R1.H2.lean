import OMAReductions.R_mo_120886_R1

open OMA.S_mo_120886

theorem OMA.solution : OMA.R_mo_120886_R1.H2 := by
  intro n r hn ⟨hr0, _hcop, hlog⟩
  by_contra hlt
  have hr1 : r = 1 := by omega
  subst hr1
  have hord1 : orderOf (n : ZMod 1) = 1 := by
    have : (n : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [this, orderOf_one]
  rw [hord1] at hlog
  have hge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    norm_num
    exact_mod_cast hn
  have hsq : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) ^ 2 := by nlinarith
  have hlt1 : Real.logb 2 (n : ℝ) ^ 2 < 1 := by exact_mod_cast hlog
  linarith
