import OMAReductions.R_mo_495431_R1_H2_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_mo_495431_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro p k _ _ hp2 hprime hrank _ hdiscr _ _
  exfalso
  have hp_eq : p = 2 := by
    have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero hp2
    rcases hprime.eq_one_or_self_of_dvd 2 hdvd with h1 | h2
    · omega
    · exact h2.symm
  subst hp_eq
  have hge := NumberField.abs_discr_ge (K := k) (by omega)
  rw [hrank, hdiscr] at hge
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hge' : (4 / 9 : ℝ) * (3 * Real.pi / 4) ^ 3 ≤ 4 := by
    norm_num at hge
    exact hge
  have hpow : (9 / 4 : ℝ) ^ 3 < (3 * Real.pi / 4) ^ 3 :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
  nlinarith
