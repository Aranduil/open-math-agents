import OMAStatements.S_mse_1726236

open OMA.S_mse_1726236

theorem OMA.solution : type_of% @OMA.S_mse_1726236.main := by
  have hp (n : ℕ) (hn : 0 < n) :
      product n = product (n-1) * (if n.Prime then (1-1/(n:ℚ))⁻¹ else 1) := by
    unfold product
    rw [Finset.prod_range_succ,show n-1+1=n by omega]
  refine ⟨?_,?_,?_⟩
  · intro n
    apply Finset.prod_pos
    intro p _
    split
    · rename_i h
      have hpR : (1:ℚ) < p := by exact_mod_cast h.one_lt
      exact inv_pos.mpr (sub_pos.mpr ((div_lt_iff₀ (by linarith)).2 (by simpa using hpR)))
    · exact zero_lt_one
  · intro p h
    have hpR : (1:ℚ) < p := by exact_mod_cast h.one_lt
    have hsub : (p:ℚ)-1 ≠ 0 := sub_ne_zero.mpr hpR.ne'
    have hp0 : (p:ℚ) ≠ 0 := by linarith
    rw [hp p h.pos,if_pos h]
    have he : (1-1/(p:ℚ))⁻¹ = p/((p:ℚ)-1) := by
      rw [show 1-1/(p:ℚ) = ((p:ℚ)-1)/p by field_simp]
      rw [inv_div]
    rw [he]
    field_simp [hsub]
    ring
  · intro n hn hp'
    rw [hp n hn,if_neg hp',mul_one]