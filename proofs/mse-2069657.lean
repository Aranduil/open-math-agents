import OMAStatements.S_mse_2069657

open OMA.S_mse_2069657

theorem OMA.solution : type_of% @OMA.S_mse_2069657.main := by
  constructor
  · intro a j ha h
    have hmul : j*(a*(1-a))=432 := by
      field_simp [ha] at h
      exact ((div_eq_iff ha).mp h).symm
    have hj : j ≠ 0 := by
      intro hz
      rw [hz,zero_mul] at hmul
      norm_num at hmul
    apply (eq_div_iff hj).2
    linear_combination -4*hmul
  · intro k hk
    let s := Real.sqrt (4*k^2-1728^2)
    have hn : 0 ≤ 4*k^2-1728^2 := by nlinarith
    have hs : s^2=4*k^2-1728^2 := Real.sq_sqrt hn
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hslt : s < -2*k := by
      by_contra! h
      have e := mul_le_mul h h (by linarith) hs0
      nlinarith only [e,hs]
    have hp : 0 < d k := by
      change 0 < -(2*k+s)/1728
      linarith only [hslt]
    have hpoly : (d k)^2+(k/432)*d k+1=0 := by
      change (-(2*k+s)/1728)^2+(k/432)*(-(2*k+s)/1728)+1=0
      linear_combination (1/2985984:ℝ)*hs
    refine ⟨hp,hpoly,?_⟩
    field_simp [hp.ne']
    linear_combination 432*hpoly