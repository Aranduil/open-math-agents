import OMAReductions.R_Green60_green_60_R2_H2_R1

/-! Absorb a fixed fourth moment constant by a single exponent. -/
-- Credit: @artnoage
-- Source: Green's open problem 60.

theorem OMA.solution : OMA.R_Green60_green_60_R2_H2_R1.H1 := by
  intro C
  refine ⟨6+C^4,by omega,?_⟩
  intro n m hn hm bound
  have nm := Nat.pow_le_pow_left hm.le
  by_cases large : C^2 ≤ n
  · have key : n^7 ≤ m^6 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
      calc
        n*n^7 = (n^4)^2 := by ring
        _ ≤ (C*m^3)^2 := Nat.pow_le_pow_left bound _
        _ = C^2 * m^6 := by ring
        _ ≤ n * m^6 := Nat.mul_le_mul_right _ large
    rw [show 6+C^4+1 = 7+C^4 by omega, pow_add, pow_add m]
    exact Nat.mul_le_mul key (nm _)
  · let k := 6 + C^4
    have small : n^2 ≤ k := by
      have h := Nat.pow_le_pow_left (le_of_not_ge large) 2
      rw [← pow_mul] at h
      exact h.trans (Nat.le_add_left _ _)
    have h := pow_add_mul_le_add_pow (b := 1) (Nat.zero_le n) (Nat.zero_le _) k
    simp only [Nat.cast_id, mul_one] at h
    calc
      n^(k+1) = n^2 * n^(k-1) := by
        rw [← pow_add, show 2 + (k-1) = k+1 by unfold k; omega]
      _ ≤ k * n^(k-1) := Nat.mul_le_mul_right _ small
      _ ≤ (n+1)^k := (Nat.le_add_left _ _).trans h
      _ ≤ m^k := Nat.pow_le_pow_left hm k
