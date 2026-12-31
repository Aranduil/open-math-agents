import OMAReductions.R_oeis_a323250_R1_H2_R2

namespace OEISA323250R2H2

open Finset

private theorem sum_geom_three_mul (p m : ℕ) :
    ∑ i ∈ range (3 * m), p ^ i = (1 + p + p ^ 2) * ∑ j ∈ range m, p ^ (3 * j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, mul_add]
    ring

private theorem dvd_sigma_prime_pow {p k : ℕ} (hp : p.Prime) (h3 : 3 ∣ k + 1) :
    1 + p + p ^ 2 ∣ ∑ d ∈ (p ^ k).divisors, d := by
  obtain ⟨m, hm⟩ := h3
  have hsum : ∑ d ∈ (p ^ k).divisors, d = ∑ i ∈ range (k + 1), p ^ i := by
    rw [Nat.divisors_prime_pow hp, sum_map]
    rfl
  rw [hsum, hm, sum_geom_three_mul]
  exact dvd_mul_right _ _

private theorem sigma_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * ∑ d ∈ b.divisors, d := by
  rw [Nat.Coprime.divisors_mul hcop, Finset.sum_map]
  simpa [Finset.sum_mul_sum, Finset.sum_product'] using
    Finset.sum_attach (a.divisors ×ˢ b.divisors) (fun p => p.1 * p.2)

private theorem quad_dvd_sigma_of_prime_dvd {n s p : ℕ} (hn : 0 < n)
    (hcard : (n ^ 2).divisors.card = 3 ^ s) (hp : p.Prime) (hpn : p ∣ n ^ 2) :
    1 + p + p ^ 2 ∣ ∑ d ∈ (n ^ 2).divisors, d := by
  have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 hn.ne'
  have hmem : p ∈ (n ^ 2).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn2⟩
  set k := (n ^ 2).factorization p
  have hk_pos : 0 < k := hp.factorization_pos_of_dvd hn2 hpn
  have hprod : (n ^ 2).divisors.card = ∏ q ∈ (n ^ 2).primeFactors, ((n ^ 2).factorization q + 1) :=
    Nat.card_divisors hn2
  have hk_dvd : k + 1 ∣ 3 ^ s := by
    rw [← hcard, hprod]
    exact Finset.dvd_prod_of_mem _ hmem
  obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hk_dvd
  have h3_dvd : 3 ∣ k + 1 := by
    rcases r with _ | r
    · simp at hr; omega
    · rw [hr, pow_succ']
      exact dvd_mul_right 3 _
  have hfact : n ^ 2 = p ^ k * (n ^ 2 / p ^ k) :=
    (Nat.mul_div_cancel' (Nat.ordProj_dvd (n ^ 2) p)).symm
  have hcop : Nat.Coprime (p ^ k) (n ^ 2 / p ^ k) := by
    have hndvd : ¬ p ∣ n ^ 2 / p ^ k := Nat.not_dvd_ordCompl hp hn2
    exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
  have hsig : ∑ d ∈ (n ^ 2).divisors, d =
      (∑ d ∈ (p ^ k).divisors, d) * ∑ d ∈ (n ^ 2 / p ^ k).divisors, d := by
    conv_lhs => rw [hfact]
    exact sigma_mul_of_coprime hcop
  rw [hsig]
  exact dvd_mul_of_dvd_left (dvd_sigma_prime_pow hp h3_dvd) _

private theorem sixth_mod_13 : ∀ a : Fin 13, a.val ^ 6 % 13 ≠ 3 ∧ a.val ^ 6 % 13 ≠ 9 := by
  decide

private theorem pow3_mod_13 (s : ℕ) (h3 : ¬ 3 ∣ s) :
    3 ^ s % 13 = 3 ∨ 3 ^ s % 13 = 9 := by
  have hpow : 3 ^ s % 13 = 3 ^ (s % 3) % 13 := by
    have h1 : 3 ^ 3 ≡ 1 [MOD 13] := by decide
    have h2 : 3 ^ (3 * (s / 3)) ≡ 1 [MOD 13] := by
      rw [pow_mul]
      simpa using h1.pow (s / 3)
    have h3' : 3 ^ s = 3 ^ (3 * (s / 3)) * 3 ^ (s % 3) := by
      rw [← pow_add, Nat.div_add_mod]
    have h4 : 3 ^ s ≡ 1 * 3 ^ (s % 3) [MOD 13] := by
      rw [h3']
      exact h2.mul_right _
    simpa [Nat.ModEq] using h4
  rw [hpow]
  have hmod : s % 3 = 1 ∨ s % 3 = 2 := by omega
  rcases hmod with h | h <;> rw [h]
  · left; decide
  · right; decide

end OEISA323250R2H2

theorem OMA.solution : OMA.R_oeis_a323250_R1_H2_R2.H2 := by
  intro n s hn hodd hcard hcong hns3
  have hs_pos : 1 ≤ s := by
    by_contra h
    have hs0 : s = 0 := by omega
    exact hns3 (hs0 ▸ dvd_zero 3)
  have hmod : ∀ d, d ∣ ∑ x ∈ (n ^ 2).divisors, x → n ^ 6 ≡ 3 ^ s [MOD d] := by
    intro d hd
    have h1 : (n ^ 2) ^ 3 ≡ 3 ^ s [MOD ∑ x ∈ (n ^ 2).divisors, x] := by
      rwa [hcard] at hcong
    have h2 : n ^ 6 = (n ^ 2) ^ 3 := by ring
    rw [h2]
    exact h1.of_dvd hd
  have hnot3 : ¬ 3 ∣ n ^ 2 := by
    intro h3n
    have h13 : 13 ∣ ∑ x ∈ (n ^ 2).divisors, x := by
      simpa using OEISA323250R2H2.quad_dvd_sigma_of_prime_dvd hn hcard Nat.prime_three h3n
    have hc13 : n ^ 6 % 13 = 3 ^ s % 13 := hmod 13 h13
    have hpow6 : n ^ 6 % 13 = (n % 13) ^ 6 % 13 := Nat.pow_mod n 6 13
    rw [hpow6] at hc13
    have hfin := OEISA323250R2H2.sixth_mod_13 ⟨n % 13, Nat.mod_lt n (by decide)⟩
    have h3s := OEISA323250R2H2.pow3_mod_13 s hns3
    rcases h3s with h | h <;> [exact hfin.1 (hc13.trans h); exact hfin.2 (hc13.trans h)]
  refine ⟨hnot3, fun p hp hpn => ?_⟩
  have hquad : 1 + p + p ^ 2 ∣ ∑ x ∈ (n ^ 2).divisors, x :=
    OEISA323250R2H2.quad_dvd_sigma_of_prime_dvd hn hcard hp hpn
  have hp3 : p % 3 = 2 := by
    have hne0 : p % 3 ≠ 0 := by
      intro h0
      exact hnot3 (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hpn)
    have hne1 : p % 3 ≠ 1 := by
      intro h1
      have h3q : 3 ∣ 1 + p + p ^ 2 := by
        have hp2 : p ^ 2 % 3 = 1 := by rw [Nat.pow_mod, h1]
        omega
      have hc3 : n ^ 6 ≡ 3 ^ s [MOD 3] := hmod 3 (dvd_trans h3q hquad)
      have h3dvd : 3 ∣ n ^ 6 := by
        have h3s : 3 ∣ 3 ^ s := dvd_pow_self 3 (by omega)
        exact (Nat.ModEq.dvd_iff hc3 (dvd_refl 3)).mpr h3s
      have h3n : 3 ∣ n := Nat.prime_three.dvd_of_dvd_pow h3dvd
      exact hnot3 (dvd_pow h3n (by decide))
    omega
  refine ⟨hp3, fun hodd_s => ?_⟩
  have hp_odd : p % 2 = 1 := by
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h2n : Even (n ^ 2) := even_iff_two_dvd.mpr hpn
      exact (Nat.not_even_iff_odd.mpr hodd) h2n
    have := hp.eq_two_or_odd
    omega
  by_contra hne11
  have hp5 : p % 12 = 5 := by omega
  set M := 1 + p + p ^ 2
  have hM12 : M % 12 = 7 := by
    have h1 : (1 + p + p ^ 2) % 12 = (1 + p % 12 + (p % 12) ^ 2) % 12 := by
      rw [Nat.add_mod, Nat.add_mod, Nat.pow_mod]
      simp [Nat.add_mod]
    dsimp only [M]
    rw [h1, hp5]
    rfl
  have hM_odd : Odd M := Nat.odd_iff.mpr (by omega)
  have hM4 : M % 4 = 3 := by omega
  have hM3 : M % 3 = 1 := by omega
  have hjac_neg : jacobiSym 3 M = -1 := by
    have hqr : jacobiSym 3 M = -jacobiSym (M : ℤ) 3 := by
      simpa using jacobiSym.quadratic_reciprocity_three_mod_four (a := 3) (b := M) (by decide) hM4
    have hM_mod3 : jacobiSym (M : ℤ) 3 = jacobiSym ((M % 3 : ℕ) : ℤ) 3 := by
      rw [jacobiSym.mod_left (M : ℤ) 3]
      congr 1
    rw [hqr, hM_mod3, hM3]
    simp
  have hcM : n ^ 6 ≡ 3 ^ s [MOD M] := hmod M hquad
  have hjac_eq : jacobiSym (n ^ 6 : ℤ) M = jacobiSym (3 ^ s : ℤ) M := by
    rw [jacobiSym.mod_left (n ^ 6 : ℤ) M, jacobiSym.mod_left (3 ^ s : ℤ) M]
    congr 1
    exact_mod_cast hcM
  have hjac_pow : jacobiSym (3 ^ s : ℤ) M = -1 := by
    rw [jacobiSym.pow_left, hjac_neg]
    exact Odd.neg_one_pow hodd_s
  have hjac_sq : jacobiSym (n ^ 6 : ℤ) M = (jacobiSym (n ^ 3 : ℤ) M) ^ 2 := by
    rw [show (n ^ 6 : ℤ) = (n ^ 3 : ℤ) ^ 2 by ring, jacobiSym.pow_left]
  have hnonneg : 0 ≤ jacobiSym (n ^ 6 : ℤ) M := by
    rw [hjac_sq]
    exact sq_nonneg _
  rw [hjac_eq, hjac_pow] at hnonneg
  omega
