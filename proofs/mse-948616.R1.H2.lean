import OMAReductions.R_mse_948616_R1

theorem OMA.solution : OMA.R_mse_948616_R1.H2 := by
  rintro d hs n ⟨k, rfl⟩ hne ⟨h1, h2⟩
  obtain ⟨p, hp, hpp⟩ : ∃ p, p.Prime ∧ p * p ∣ d + 1 := by simpa [Nat.squarefree_iff_prime_squarefree] using hs
  have : 2 ≤ k := by by_contra! c; interval_cases k <;> simp at h1 hne
  have := Nat.mul_le_mul_left (d + 1) this
  have e := ((h2 p).of_dvd (Int.natCast_dvd_natCast.2 (hpp.mul_right k))).dvd
  have f : ((p * p : ℕ) : ℤ) ∣ (p : ℤ) ^ ((d + 1) * k - d) := by
    rw [Nat.cast_mul, ← sq]; exact pow_dvd_pow _ (by omega)
  have : (p : ℤ) * p ≤ p := Int.le_of_dvd (by exact_mod_cast hp.pos) (by simpa using dvd_add e f)
  nlinarith [hp.two_le]
