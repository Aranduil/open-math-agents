import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro c q d hc75 hodd hsq hpf _hc9 hc25 _h3 _hc3 hq3 _hd hd6 hord
  exfalso
  have hq_mem : q ∈ c.primeFactors := by rw [hpf]; simp
  obtain ⟨hq_prime, hq_dvd, hc_ne⟩ := Nat.mem_primeFactors.mp hq_mem
  have hq2_dvd : q ^ 2 ∣ c := (hq_prime.pow_dvd_iff_le_factorization hc_ne).mpr (hsq q hq_mem)
  have hq2_le : q ^ 2 ≤ 75 := (Nat.le_of_dvd (by omega) hq2_dvd).trans hc75
  have hq_le : q ≤ 8 := by nlinarith
  have hq_eq : q = 5 := by
    have hq_ne2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨m, hm⟩ := hq_dvd
      omega
    interval_cases q <;> first | rfl | omega | exact absurd hq_prime (by decide)
  subst hq_eq
  have h4 : (4 : ZMod 5) ^ 2 = 1 := by decide
  have hd2 : d ∣ 2 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one h4
  have hd_le : d ≤ 2 := Nat.le_of_dvd (by decide) hd2
  omega
