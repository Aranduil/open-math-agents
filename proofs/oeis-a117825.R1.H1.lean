import OMAReductions.R_oeis_a117825_R1

-- Credit: @Aranduil

open scoped Pointwise

theorem OMA.solution : OMA.R_oeis_a117825_R1.H1 := by
  intro h hh p q hp hq hqh hpq
  by_contra hph
  have hpqlt : p < q := lt_of_le_of_ne hpq (by rintro rfl; exact hph hqh)
  obtain ⟨k, rfl⟩ := hqh
  have hk : 0 < k := Nat.pos_of_mul_pos_left hh.1
  have hpk : ¬ p ∣ k := fun hd => hph (dvd_mul_of_dvd_right hd _)
  have hc := hh.2 (p * k) (Nat.mul_pos hp.pos hk) (Nat.mul_lt_mul_of_pos_right hpqlt hk)
  rw [Nat.Coprime.card_divisors_mul (hp.coprime_iff_not_dvd.mpr hpk)] at hc
  have hb : (q * k).divisors.card ≤ q.divisors.card * k.divisors.card := by
    rw [Nat.divisors_mul]
    exact Finset.card_mul_le
  have small : p.divisors.card = 2 := by simp [hp.divisors, hp.ne_one.symm]
  have large : q.divisors.card = 2 := by simp [hq.divisors, hq.ne_one.symm]
  rw [small] at hc
  rw [large] at hb
  exact (not_lt_of_ge hb) hc
