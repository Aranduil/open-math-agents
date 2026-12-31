import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R2_H3_R3

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R2_H3_R3.H3 := by
  intro n hn
  have hpos : 0 < n := hn.2
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne').symm.trans
      (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
  have hne1 : n ≠ 1 := by
    intro h1
    rw [h1] at hn
    simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] at hn
  have h2dvd : 2 ∣ n := by
    by_contra h2nd
    have hpf_ne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    have hnot2 : 2 ∉ n.primeFactors := fun h => h2nd (Nat.dvd_of_mem_primeFactors h)
    have hcard : 2 ≤ n.primeFactors.card := by
      by_contra hlt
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
    have h4 : 4 ∣ 2 * n := by
      rw [← hprod]
      refine dvd_trans ?_ (Finset.prod_dvd_prod_of_dvd (fun _ => 2) (fun p => 1 + p ^ n.factorization p) fun p hp => ?_)
      · rw [Finset.prod_const]
        exact Nat.pow_dvd_pow 2 hcard
      · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hne2 : p ≠ 2 := fun h => hnot2 (h ▸ hp)
        have hpo : Odd p := hpp.odd_of_ne_two hne2
        rw [add_comm, ← even_iff_two_dvd]
        exact hpo.pow.add_one
    obtain ⟨k, hk⟩ := h4
    exact h2nd ⟨k, by omega⟩
  have hv2_pos : 0 < n.factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd hpos.ne' h2dvd
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hsplit : (1 + 2 ^ n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n := by
    rw [Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem]
    exact hprod
  have hpow_dvd : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
  have hn_eq : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' hpow_dvd]
  have hdvd_mul : 2 ^ n.factorization 2 + 1 ∣ 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    rw [← hn_eq, ← hsplit, add_comm 1 (2 ^ n.factorization 2)]
    exact dvd_mul_right _ _
  have hcop : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ (n.factorization 2 + 1)) := by
    refine Nat.Coprime.pow_right _ ?_
    refine (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).symm
    have h2pow : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 hv2_pos.ne'
    intro h
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2pow).mp h
    omega
  exact ⟨hv2_pos, hcop.dvd_of_dvd_mul_left hdvd_mul⟩
