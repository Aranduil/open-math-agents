import OMAReductions.R_Erdos711_erdos_711_parts_i_R3

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos711_erdos_711_parts_i_R3.H1 := by
  intro hcore
  classical
  choose! N hN using hcore
  let S : ℕ → Finset ℕ := fun n => (Finset.Icc 1 n).filter (fun j => N j ≤ n)
  have hS : ∀ j n, 1 ≤ j → j ≤ n → N j ≤ n → j ∈ S n := fun j n h1 h2 h3 =>
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, h3⟩
  refine ⟨fun n => 1 / (((S n).sup id : ℕ) : ℝ), (isLittleO_one_iff ℝ).2
    (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_atTop.2 fun J =>
      (eventually_ge_atTop (max (J + 1) (N (J + 1)))).mono fun n hn =>
        (Nat.le_add_right J 1).trans (Finset.le_sup (f := id) (hS _ _ (by omega) (by omega) (by omega))))), ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (N 1))] with n hn m
  obtain ⟨k, hk, hkK⟩ := Finset.exists_mem_eq_sup (S n) ⟨1, hS 1 n le_rfl (by omega) (by omega)⟩ id
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk
  obtain ⟨L, hL, hpow⟩ := hN k hk.1.1 n hk.2 m
  refine ⟨L, hL, le_of_pow_le_pow_left₀ (n := k) (by omega) (Real.rpow_nonneg (by positivity) _) ?_⟩
  rw [hkK, id, Real.rpow_eq_pow, ← Real.rpow_natCast (_ ^ (_ : ℝ)), ← Real.rpow_mul (by positivity), add_mul, one_mul,
    one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega))]
  exact_mod_cast hpow
