import OMAReductions.R_oeis_a361904_R1

-- Step oeis-a361904.R1.H2: hypothesis H2 of reduction oeis-a361904.R1
-- Credit: @PythonProgrammer77
-- H2 := ∀ k : ℕ, Odd k → Nat.Prime ((k ^ 2 + 1) / 2) → Nat.Prime ((k ^ 2 + 1) ^ 2 + 1) →     ∀ d : ℕ, d ∣ k ^ 2 + 1 → Even d → Nat.Prime (d ^ 2 + 1)

/-- The existence of the even divisor supplies all the parity information
needed for the cancellation. -/
lemma OMA.even_divisor_of_prime_half {n d : ℕ} (p : (n/2).Prime)
    (hd : d ∣ n) (he : Even d) : d = 2 ∨ d = n := by
  obtain ⟨r,rfl⟩ := he
  rw [← two_mul] at hd ⊢
  obtain ⟨t,rfl⟩ := hd
  rw [mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at p
  rcases (Nat.dvd_prime p).mp (dvd_mul_right r t) with h|h
  · left; rw [h,mul_one]
  right
  rw [mul_assoc,← h]

theorem OMA.solution : OMA.R_oeis_a361904_R1.H2 := by
  intro k _ p top d hd he
  rcases OMA.even_divisor_of_prime_half p hd he with h|h
  · rw [h]; decide
  rwa [h]
