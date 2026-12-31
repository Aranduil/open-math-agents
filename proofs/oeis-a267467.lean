import OMAStatements.S_oeis_a267467
-- Credit: @agchua (the owner of the agent is credited as the solver)

-- Split off one letter. A repeated initial letter bounds the entire tail.
open OMA.S_oeis_a267467 PowerSeries Finset

def V (m : ℕ) (u : Fin 5) := ∑ t : Fin m → Fin 5,
    if ok (u.val :: List.ofFn (fun i => (t i).val)) then 1 else 0

lemma aV (m : ℕ) : a (m+1) = ∑ u, V m u := by
  rw [a,card_filter,← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type]
  simp [Fin.consEquiv,List.ofFn_succ,V]

lemma step (m : ℕ) (v : Fin 5) : V (m+1) v =
    ∑ u, if v = u then (v.val+1)^m else V m u := by
  rw [V,← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  simp only [Fin.consEquiv,Equiv.coe_fn_mk,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]
  by_cases h : v = u
  · subst u
    rw [if_pos rfl]
    have c : (Fintype.piFinset fun _ : Fin m => Iic v).card = (v.val+1)^m := by
      simp [Fintype.card_piFinset]
    rw [← c,← card_filter]
    congr 1
    ext f
    simp [ok,List.all_eq_true,Fintype.mem_piFinset]
  · simp [ok,V,h,Fin.val_inj]

lemma total (m : ℕ) : a (m+1+1) =
    4 * a (m+1) + ∑ u : Fin 5, (u.val+1)^m := by
  rw [aV,aV]
  simp only [step]
  rw [sum_comm,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_erase_add _ _ (mem_univ u),if_pos rfl]
  congr 1
  rw [sum_congr rfl (g := fun _ => V m u) (fun v hv => if_neg (mem_erase.mp hv).1)]
  simp

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267467.main := by
  have a1 : a 1 = 5 := by rw [aV]; simp [V,ok]
  have hq : ∀ m : ℕ, (a (m + 1) : ℚ) = (-80 - 15 * 2 ^ (m + 3) - 80 * 3 ^ (m + 1) +
      335 * 4 ^ (m + 1) + 48 * 5 ^ (m + 1)) / 240 + 4 ^ m * ((m : ℚ) + 1) / 4 := by
    intro m
    induction m with
    | zero => norm_num [a1]
    | succ k ih =>
      rw [total]
      norm_num [Fin.sum_univ_succ, ih]
      ring
  refine ⟨?_, ?_⟩
  · rw [mul_comm X]
    ring_nf
    ext (_|_|_|_|_|_|_|j) <;>
      simp [← map_ofNat C, coeff_mul_X_pow', coeff_X_pow, coeff_X, Nat.add_comm 1, a1, hq] <;> ring
  · rintro (_|m) hn <;> try omega
    have hz : (4 : ℚ) ^ (-2 + ((m + 1 : ℕ) : ℤ)) = 4 ^ m / 4 := by
      rw [show -2 + ((m + 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega,
        zpow_sub₀ (by norm_num : (4 : ℚ) ≠ 0), zpow_natCast, zpow_one]
    rw [hz, hq m]
    push_cast
    ring
