import OMAStatements.S_mo_242304_c2

-- Credit: @bigdegenenergy
-- Source: https://mathoverflow.net/questions/242304
open OMA.S_mo_242304_c2
open Filter

theorem OMA.solution : type_of% @OMA.S_mo_242304_c2.main := by
  classical
  intro ⟨c, hc, N, h⟩
  have hg := (tendsto_exp_mul_div_rpow_atTop c (Real.log 2)
    (Real.log_pos (by norm_num))).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hpow⟩ := ((eventually_gt_atTop N).and (hg.eventually_gt_atTop 1)).exists
  have hnpos : 0 < n := by omega
  change 1 < Real.exp (Real.log 2 * (n : ℝ)) / (n : ℝ) ^ c at hpow
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num), one_lt_div (by positivity)] at hpow
  let m := 2 ^ (n + 1) - 1
  have hnexp := n.lt_two_pow_self
  have hm : 2 ^ n ≤ m := by dsimp [m]; rw [pow_succ]; omega
  have hcard : Fintype.card (Fin (n + 1) → Bool) = m + 1 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    dsimp [m]
    have hp : 0 < 2 ^ (n + 1) := pow_pos (by decide) _
    omega
  let e : Fin (m + 1) ≃ (Fin (n + 1) → Bool) :=
    (finCongr hcard.symm).trans (Fintype.equivFin _).symm
  let f := e.trans (Equiv.swap (e (Fin.last m)) (fun _ => true))
  have hf : f (Fin.last m) = fun _ => true := by
    exact Equiv.swap_apply_left _ _
  refine h n m hn.le (by omega)
    (hpow.trans_le (by exact_mod_cast hm)) ?_
  refine ⟨fun i j => f j i, ?_, f.injective, ?_, ?_⟩
  · intro i k hik
    obtain ⟨j, hj⟩ := f.surjective (fun a => decide (a = i))
    have hh := congrFun hik j
    change f j i = f j k at hh
    simpa [hj, eq_comm] using hh.symm
  · exact ⟨Fin.last m, congrFun hf _⟩
  · exact ⟨Fin.last n, congrFun hf _⟩
