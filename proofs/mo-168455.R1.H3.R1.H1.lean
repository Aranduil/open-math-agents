import OMAReductions.R_mo_168455_R1_H3_R1

-- Credit: @artnoage
-- Source: https://mathoverflow.net/questions/168455
-- The fixed point of x ↦ 1/(2+x) supplies the periodic tail.
theorem OMA.solution : OMA.R_mo_168455_R1_H3_R1.H1 := by
  let z := Real.sqrt 2 - 1
  have sq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hz : 0 < z := by unfold z; nlinarith [Real.sqrt_nonneg 2]
  have uz : z < 1 := by unfold z; nlinarith
  have fix : ((↑(2:ℕ) : ℝ) + z)⁻¹ = z := by
    apply inv_eq_of_mul_eq_one_right
    unfold z
    push_cast
    nlinarith
  obtain ⟨_,_,hd,ht,_⟩ := OMA.R_mo_168455_R1_H3_R1.prepend 2 Nat.prime_two z hz uz
  rw [fix] at hd ht
  refine ⟨z,hz,uz,?_⟩
  intro i
  induction i with
  | zero => simpa using hd
  | succ i ih => exact (ht i).trans ih
