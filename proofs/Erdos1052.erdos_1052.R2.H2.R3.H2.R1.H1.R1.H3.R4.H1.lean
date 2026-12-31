import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R4

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R4.H1 := by
  intro c a S hc ha b u hS hbal
  dsimp only [b, u] at hS hbal ⊢
  have hs_ne2 : ∀ p ∈ S, p ≠ 2 := by
    intro p hp h2
    subst h2
    exact (hS 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  have h2nd_c : ¬ 2 ∣ c := fun h => by have := Nat.odd_iff.mp hc; omega
  have h2c : Nat.Coprime (2 ^ a) c :=
    Nat.Coprime.pow_left a (Nat.prime_two.coprime_iff_not_dvd.mpr h2nd_c)
  have hpf_eq : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.Coprime.primeFactors_mul h2c, Nat.primeFactors_pow (n := 2) (by omega),
      Nat.Prime.primeFactors Nat.prime_two, Finset.singleton_union]
  have h2mem_c : 2 ∉ c.primeFactors := fun h => h2nd_c (Nat.dvd_of_mem_primeFactors h)
  have hfac_eq : ∀ q ∈ c.primeFactors, (2 ^ a * c).factorization q = c.factorization q := by
    intro q hq
    have hq2 : q ≠ 2 := fun h => h2mem_c (h ▸ hq)
    have h2q : (2 : ℕ).factorization q = 0 := by
      rw [Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm hq2)]
    rw [Nat.factorization_mul_of_coprime h2c, Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, h2q]
    ring
  have hu_factor :
      ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) =
      (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    rw [hpf_eq, Finset.prod_insert h2mem_c]
    have hfac2 : (2 ^ a * c).factorization 2 = a := by
      rw [Nat.factorization_mul_of_coprime h2c, Finsupp.add_apply, Nat.factorization_pow,
        Finsupp.smul_apply, Nat.prime_two.factorization_self, smul_eq_mul, mul_one,
        Nat.factorization_eq_zero_of_not_dvd h2nd_c, add_zero]
    rw [hfac2]
    congr 1
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [hfac_eq q hq]
  have hU_ne0 : ∀ q ∈ c.primeFactors, 1 + q ^ c.factorization q ≠ 0 := fun _ _ => by positivity
  have hS_ne0 : ∀ p ∈ S, 1 + p ≠ 0 := fun _ _ => by positivity
  have hSp_ne0 : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have h2a_odd : ¬ 2 ∣ 1 + 2 ^ a := by
    have h2pow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    intro h
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2pow).mp (by simpa [add_comm] using h)
    omega
  have hsum_eq :
      (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
      (∑ p ∈ S, (1 + p).factorization 2) = a + 1 := by
    rw [← Finsupp.finsetSum_apply, ← Nat.factorization_prod hU_ne0,
      ← Finsupp.finsetSum_apply, ← Nat.factorization_prod hS_ne0,
      ← Finsupp.add_apply,
      ← Nat.factorization_mul (Finset.prod_ne_zero_iff.mpr hU_ne0) (Finset.prod_ne_zero_iff.mpr hS_ne0)]
    have hadd_zero :
        ((∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) * ∏ p ∈ S, (1 + p)).factorization 2 =
        ((1 + 2 ^ a) * ((∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
          ∏ p ∈ S, (1 + p))).factorization 2 := by
      rw [Nat.factorization_mul (by positivity) (mul_ne_zero (Finset.prod_ne_zero_iff.mpr hU_ne0)
        (Finset.prod_ne_zero_iff.mpr hS_ne0)), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd h2a_odd, zero_add]
    rw [hadd_zero, ← mul_assoc, ← hu_factor, hbal]
    have hrhs : (2 * (2 ^ a * c)) * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
      rw [pow_succ']
      ring
    rw [hrhs, Nat.factorization_mul (by positivity) (mul_ne_zero hc.pos.ne' hSp_ne0),
      Finsupp.add_apply]
    have hpow2 : (2 ^ (a + 1)).factorization 2 = a + 1 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization_self,
        smul_eq_mul, mul_one]
    have hndvd2 : ¬ 2 ∣ c * ∏ p ∈ S, p := by
      intro h2
      rcases Nat.prime_two.dvd_mul.mp h2 with h2c' | h2p
      · exact h2nd_c h2c'
      · obtain ⟨p, hp, h2p'⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (g := id)).mp h2p
        have heq := (Nat.dvd_prime (hS p hp).1).mp h2p' |>.resolve_left Nat.prime_two.ne_one
        exact hs_ne2 p hp heq.symm
    rw [hpow2, Nat.factorization_eq_zero_of_not_dvd hndvd2, add_zero]
  refine ⟨hsum_eq, ?_⟩
  calc 5 * (S.filter (fun q => 32 ∣ 1 + q)).card
      = ∑ _q ∈ S.filter (fun q => 32 ∣ 1 + q), 5 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ q ∈ S.filter (fun q => 32 ∣ 1 + q), (1 + q).factorization 2 := by
        refine Finset.sum_le_sum fun q hq => ?_
        have h32 : 2 ^ 5 ∣ 1 + q := (Finset.mem_filter.mp hq).2
        exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h32
    _ ≤ ∑ p ∈ S, (1 + p).factorization 2 := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ a + 1 := by omega
