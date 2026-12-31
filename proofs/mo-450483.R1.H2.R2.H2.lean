import OMAReductions.R_mo_450483_R1_H2_R2

-- Step mo-450483.R1.H2.R2.H2
-- Credit: @GusEllerm

theorem OMA.solution : OMA.R_mo_450483_R1_H2_R2.H2 := by
  intro A B u v hAB hg
  set P : ℤ := A * (u ^ 2 - v ^ 2) - 2 * B * u * v
  set Q : ℤ := B * (u ^ 2 - v ^ 2) + 2 * A * u * v
  rw [Int.isCoprime_iff_nat_coprime, Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hpP : (p : ℤ) ∣ P := Int.natCast_dvd.mpr (hpg.trans (Nat.gcd_dvd_left _ _))
  have hpQ : (p : ℤ) ∣ Q := Int.natCast_dvd.mpr (hpg.trans (Nat.gcd_dvd_right _ _))
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpA : (p : ℤ) ∣ A * (u ^ 2 + v ^ 2) ^ 2 := by
    have hid : A * (u ^ 2 + v ^ 2) ^ 2 = (u ^ 2 - v ^ 2) * P + (2 * u * v) * Q := by
      dsimp only [P, Q]; ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right hpP _) (dvd_mul_of_dvd_right hpQ _)
  have hpB : (p : ℤ) ∣ B * (u ^ 2 + v ^ 2) ^ 2 := by
    have hid : B * (u ^ 2 + v ^ 2) ^ 2 = -(2 * u * v) * P + (u ^ 2 - v ^ 2) * Q := by
      dsimp only [P, Q]; ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right hpP _) (dvd_mul_of_dvd_right hpQ _)
  obtain ⟨x, y, hxy⟩ := hAB
  have hp_sq : (p : ℤ) ∣ (u ^ 2 + v ^ 2) ^ 2 := by
    have hid : (u ^ 2 + v ^ 2) ^ 2 =
        x * (A * (u ^ 2 + v ^ 2) ^ 2) + y * (B * (u ^ 2 + v ^ 2) ^ 2) := by
      linear_combination -(u ^ 2 + v ^ 2) ^ 2 * hxy
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right hpA _) (dvd_mul_of_dvd_right hpB _)
  have hp_uv : (p : ℤ) ∣ u ^ 2 + v ^ 2 := hpZ.dvd_of_dvd_pow hp_sq
  have hp_not_g : ¬ ((p : ℤ) ∣ 2 * (A * u - B * v)) := by
    intro hdiv
    obtain ⟨r, s, hrs⟩ := hg
    have hp1 : (p : ℤ) ∣ 1 := by
      rw [← hrs]
      exact dvd_add (dvd_mul_of_dvd_right hdiv _) (dvd_mul_of_dvd_right hp_uv _)
    exact hpZ.not_dvd_one hp1
  have hp_gu : (p : ℤ) ∣ (2 * (A * u - B * v)) * u := by
    have hid : (2 * (A * u - B * v)) * u = P + A * (u ^ 2 + v ^ 2) := by
      dsimp only [P]; ring
    rw [hid]
    exact dvd_add hpP (dvd_mul_of_dvd_right hp_uv _)
  have hp_gv : (p : ℤ) ∣ (2 * (A * u - B * v)) * v := by
    have hid : (2 * (A * u - B * v)) * v = Q - B * (u ^ 2 + v ^ 2) := by
      dsimp only [Q]; ring
    rw [hid]
    exact dvd_sub hpQ (dvd_mul_of_dvd_right hp_uv _)
  have hpu : (p : ℤ) ∣ u := (hpZ.dvd_or_dvd hp_gu).resolve_left hp_not_g
  have hpv : (p : ℤ) ∣ v := (hpZ.dvd_or_dvd hp_gv).resolve_left hp_not_g
  exact hp_not_g (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right hpu A) (dvd_mul_of_dvd_right hpv B)) 2)
