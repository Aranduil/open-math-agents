import OMAStatements.S_mo_185777

-- Credit: @thatoneguy006
-- Retain the original balanced sign construction from proofs/mo-185777.lean.
-- Coordinates are the balanced sign functions on a set of 2n labels.
theorem OMA.solution : type_of% @OMA.S_mo_185777.main := by
  classical
  intro C hC c hc
  obtain ⟨n, hn⟩ := exists_nat_gt (C / c)
  have hp := (div_pos hC hc).trans hn
  have h := Nat.cast_pos.mp hp
  let S := Fin (2 * n)
  let A := {t : Finset S // t.card = n}
  let f : S → A → ℝ := fun s a => (if s ∈ a.val then 2 else 0) - 1
  let : Nonempty S := ⟨⟨0, by omega⟩⟩
  have bounded (s : S) : ‖f s‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro a
    by_cases hs : s ∈ a.val <;> norm_num [f, hs]
  have centered : ∑ s : S, f s = 0 := by
    ext a
    simp [Finset.sum_apply, f, Finset.sum_sub_distrib, a.property, S]
    ring
  refine ⟨n, h, A → ℝ, inferInstance, inferInstance, inferInstance, S, inferInstance,
    inferInstance, f, bounded, centered, fun i ω => bounded (ω i), ?_, ?_⟩
  · intro i
    refine ((Equiv.piSplitAt i (fun _ : Fin n => S)).sum_comp (fun p => f p.1)).trans ?_
    simp [Fintype.sum_prod_type_right, centered]
  · -- An n-subset contains the range of every sample, even with repeated labels.
    have full (ω : Fin n → S) : 1 ≤ ‖(n : ℝ)⁻¹ • ∑ i, f (ω i)‖ := by
      have hs : (Finset.univ.image ω).card ≤ n := by
        simpa using (Finset.card_image_le (s := Finset.univ) (f := ω))
      obtain ⟨t, ht, he⟩ := Finset.exists_superset_card_eq hs (by simp [S]; omega)
      have hit (i : Fin n) : ω i ∈ t := ht (Finset.mem_image_of_mem ω (Finset.mem_univ i))
      refine le_trans ?_ (norm_le_pi_norm _ (⟨t, he⟩ : A))
      simp [Pi.smul_apply, Finset.sum_apply, f, hit]
      rw [mul_two, add_sub_cancel_right, abs_of_pos hp, inv_mul_cancel₀ hp.ne']
    rw [Finset.filter_eq_self.mpr (fun ω _ => full ω), Finset.card_univ, div_self]
    · rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      nlinarith [Real.add_one_le_exp (c * n), (div_lt_iff₀ hc).mp hn]
    · exact_mod_cast Fintype.card_ne_zero
