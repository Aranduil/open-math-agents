import OMAStatements.S_oeis_a267470

-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Group by the first two entries, and sum over the first entry.
open OMA.S_oeis_a267470 PowerSeries Finset

private def v (m : ℕ) (u : Fin 8) := ∑ t : Fin m → Fin 8,
    if ok (u.val :: List.ofFn (fun i => (t i).val)) then 1 else 0

private theorem first (m : ℕ) : a (m+1) = ∑ u, v m u := by
  rw [a,card_filter,← (Fin.consEquiv fun _ => Fin 8).sum_comp,Fintype.sum_prod_type]
  simp [Fin.consEquiv,List.ofFn_succ,v]

private theorem step (m : ℕ) (x : Fin 8) :
    v (m+1) x = ∑ u, if x=u then (x.val+1)^m else v m u := by
  rw [v,← (Fin.consEquiv fun _ => Fin 8).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  simp only [Fin.consEquiv,Equiv.coe_fn_mk,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,ok.eq_1]
  by_cases h : x = u
  · subst u
    have c : (Fintype.piFinset fun _ : Fin m => Iic x).card = (x.val+1)^m := by
      simp [Fintype.card_piFinset]
    rw [if_pos rfl,← c,← card_filter]
    congr 1
    ext f
    simp [List.all_eq_true,Fintype.mem_piFinset]
  · simp [v,h,Fin.val_inj]

private lemma total (m : ℕ) : a (m+1+1) =
    7 * a (m+1) + ∑ u : Fin 8, (u.val+1)^m := by
  rw [first,first]
  simp only [step]
  rw [sum_comm,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_erase_add _ _ (mem_univ u),if_pos rfl]
  congr 1
  rw [sum_congr rfl (g := fun _ => v m u) (fun x hx => if_neg (mem_erase.mp hx).1)]
  simp

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267470.main := by
  have a1 : a 1 = 8 := by rw [first]; simp [v,ok]
  have hq (m : ℕ) : (a (m+1) : ℚ) = (-980 - 147*2^(m+3) - 245*2^(2*m+3) -
      490*3^(m+1) - 245*2^(m+3)*3^(m+1) - 588*5^(m+1) +
      7818*7^(m+1) + 735*8^(m+1) + 120*7^(m+1)*(m+1:ℚ)) / 5880 := by
    induction m with
    | zero => norm_num [a1]
    | succ k ih =>
      rw [total]
      norm_num [Fin.sum_univ_succ,ih]
      have h6 : (6:ℚ)^k = 2^k * 3^k := by rw [← mul_pow]; norm_num
      have h4 : (4:ℚ)^k = 2^k * 2^k := by rw [← mul_pow]; norm_num
      linear_combination h4+h6
  refine ⟨?_, ?_⟩
  · rw [mul_comm X]
    ring_nf
    ext (_|_|_|_|_|_|_|_|_|_|j) <;>
      simp [← map_ofNat C, coeff_mul_X_pow', coeff_X_pow, coeff_X, Nat.add_comm 1, hq] <;> ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hq m]
    push_cast
    ring
