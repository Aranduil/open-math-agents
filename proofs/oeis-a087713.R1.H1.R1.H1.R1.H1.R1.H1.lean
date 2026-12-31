import OMAReductions.R_oeis_a087713_R1_H1_R1_H1_R1_H1_R1

-- Step oeis-a087713.R1.H1.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a087713.R1.H1.R1.H1.R1.H1.R1
-- Credit: @thegt1255-rgb

open OMA.S_oeis_a087713

theorem OMA.solution : OMA.R_oeis_a087713_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro p q hle hp hq h5 hdiv
  have hp2 : p ≠ 2 := by
    rintro rfl
    have := Nat.le_of_dvd (by omega : 0 < 2 + 1) hdiv
    omega
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  obtain ⟨m, hm⟩ := hdiv
  have hpeven : Even (p + 1) := by
    rcases hpodd with ⟨a, ha⟩
    exact ⟨a + 1, by omega⟩
  have hmeven : Even m := by
    have h := hpeven
    rw [hm] at h
    rcases Nat.even_mul.mp h with hq_even | hm_even
    · rcases hqodd with ⟨a, ha⟩
      rcases hq_even with ⟨b, hb⟩
      omega
    · exact hm_even
  by_cases hm2 : m = 2
  · rw [hm2] at hm
    refine ⟨q, p, hq, le_rfl, hp, le_rfl, Or.inl ?_⟩
    omega
  · have hm4 : 4 ≤ m := by
      rcases hmeven with ⟨t, ht⟩
      have ht0 : t ≠ 0 := by
        intro h0
        subst h0
        rw [ht, Nat.mul_zero] at hm
        omega
      have ht1 : t ≠ 1 := by
        intro h1
        subst h1
        omega
      omega
    have hbig : 4 * q ≤ p + 1 := by
      rw [hm]
      calc 4 * q = q * 4 := by ring
        _ ≤ q * m := Nat.mul_le_mul_left q hm4
    have hqle : q ≤ 75 := by omega
    by_cases h7 : q ≤ 7
    · exact ⟨7, 13, by norm_num, by omega, by norm_num, by omega, by norm_num⟩
    · by_cases h11 : q ≤ 11
      · exact ⟨11, 23, by norm_num, by omega, by norm_num, by omega, by norm_num⟩
      · by_cases h23 : q ≤ 23
        · exact ⟨23, 47, by norm_num, by omega, by norm_num, by omega, by norm_num⟩
        · by_cases h41 : q ≤ 41
          · exact ⟨41, 83, by norm_num, by omega, by norm_num, by omega, by norm_num⟩
          · exact ⟨83, 167, by norm_num, by omega, by norm_num, by omega, by norm_num⟩
