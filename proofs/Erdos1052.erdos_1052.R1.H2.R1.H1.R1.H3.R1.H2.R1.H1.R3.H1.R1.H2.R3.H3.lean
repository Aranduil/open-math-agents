import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H2_R3

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H2_R3.H3 := by
  intro n hn
  have hpos : 0 < n := hn.2
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hne1 : n ≠ 1 := by
    intro h1
    rw [h1] at hn
    simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] at hn
  have hev_prod : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_)
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 n.primeFactors))
    have hmem := Finset.mem_erase.mp hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hmem.2
    have hpo : Odd p := hpp.odd_of_ne_two hmem.1
    rw [add_comm, ← even_iff_two_dvd]
    exact hpo.pow.add_one
  refine ⟨?_, hev_prod⟩
  rw [even_iff_two_dvd]
  by_contra h2nd
  have hpf_ne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hnot2 : 2 ∉ n.primeFactors := fun h => h2nd (Nat.dvd_of_mem_primeFactors h)
  have herase : n.primeFactors.erase 2 = n.primeFactors := Finset.erase_eq_of_notMem hnot2
  have hcard : 2 ≤ n.primeFactors.card := by
    by_contra hlt
    have hle1 : n.primeFactors.card ≤ 1 := by omega
    have h1 : n.primeFactors.card = 1 := by
      have hpos_card : 0 < n.primeFactors.card := Finset.card_pos.mpr hpf_ne
      omega
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hp]; exact Finset.mem_singleton_self p)
    have hfac : 0 < n.factorization p :=
      hpp.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors (by rw [hp]; exact Finset.mem_singleton_self p))
    have hn_eq : n = p ^ n.factorization p := by
      have hs := Nat.prod_primeFactors_pow_factorization hpos.ne'
      rw [hp, Finset.prod_singleton] at hs
      exact hs
    rw [hp, Finset.prod_singleton] at hprod
    set k := p ^ n.factorization p
    have hprod' : 1 + k = 2 * k := by
      have hk_eq : n = k := hn_eq
      conv_rhs at hprod => rw [hk_eq]
      exact hprod
    have hge2 : 2 ≤ k := by
      calc 2 ≤ p := hpp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpp.pos hfac
    omega
  rw [herase] at hev_prod
  have h4 : 4 ∣ 2 * n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ∣ 2 ^ n.primeFactors.card := Nat.pow_dvd_pow 2 hcard
      _ ∣ 2 * n := hev_prod
  obtain ⟨k, hk⟩ := h4
  have hk2 : 2 ∣ n := ⟨k, by omega⟩
  exact h2nd hk2
