import OMAReductions.R_mo_468790_R3_H1_R1

-- Credit: @GusEllerm

theorem OMA.solution : OMA.R_mo_468790_R3_H1_R1.H2 := by
  refine (LinearIndependent.iff_fractionRing ℤ ℚ).1 (Fintype.linearIndependent_iff.2 fun g hg => ?_)
  have hq : (2 : ℚ) ^ g 0 * 3 ^ g 1 * 5 ^ g 2 = 1 := by
    have := congrArg ((2 : ℝ) ^ ·) hg
    simp [Fin.sum_univ_three, Real.rpow_add, mul_comm (Int.cast _ : ℝ), Real.rpow_mul,
      Real.rpow_logb] at this
    exact Rat.cast_injective (α := ℝ) (by simpa using this)
  have key (p : ℕ) [Fact p.Prime] :
      g 0 * padicValRat p 2 + g 1 * padicValRat p 3 + g 2 * padicValRat p 5 = 0 := by
    simpa (disch := positivity) [padicValRat.mul] using congrArg (padicValRat p) hq
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h2 := key 2
  have h3 := key 3
  have h5 := key 5
  simp [padicValRat, padicValInt, padicValNat_primes] at h2 h3 h5
  intro i
  fin_cases i <;> assumption
