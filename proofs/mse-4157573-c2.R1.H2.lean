import OMAReductions.R_mse_4157573_c2_R1

-- Credit: @GusEllerm

namespace OMA.P_mse_4157573_c2_R1_H2

private lemma split_two_pow : ∀ n : ℕ, n ≠ 0 → ∃ q u : ℕ, Odd u ∧ n = 2 ^ q * u := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h2 : 2 ∣ n
    · obtain ⟨k, rfl⟩ := h2
      have hk0 : k ≠ 0 := by omega
      have hkl : k < 2 * k := by omega
      obtain ⟨q, u, hu, hkq⟩ := ih k hkl hk0
      refine ⟨q + 1, u, hu, ?_⟩
      rw [hkq, pow_succ']
      ring
    · refine ⟨0, n, ?_, by simp⟩
      exact Nat.odd_iff.mpr (by omega)

private lemma sum_range_two_pow (q : ℕ) :
    ∑ i ∈ Finset.range (q + 1), 2 ^ i = 2 ^ (q + 1) - 1 := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ (q + 1) := Nat.one_le_pow _ _ (by decide)
    have hpow : 2 ^ (q + 2) = 2 ^ (q + 1) + 2 ^ (q + 1) := by
      rw [pow_succ]; omega
    omega

private lemma even_perfect_euclid_euler {n : ℕ} (heven : Even n) (hperf : Nat.Perfect n) :
    ∃ q : ℕ, (2 ^ (q + 1) - 1).Prime ∧ n = 2 ^ q * (2 ^ (q + 1) - 1) := by
  have hnpos : 0 < n := hperf.2
  obtain ⟨q, u, hu_odd, hn_eq⟩ := split_two_pow n (by omega)
  have hq1 : 1 ≤ q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    rw [hq0, pow_zero, one_mul] at hn_eq
    rw [hn_eq] at heven
    exact (Nat.not_even_iff_odd.mpr hu_odd) heven
  have hupos : 0 < u := by
    by_contra h0
    have hu0 : u = 0 := by omega
    rw [hu0, mul_zero] at hn_eq
    omega
  have hcop2 : Nat.Coprime 2 u := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    intro h2u
    have heu : Even u := even_iff_two_dvd.mpr h2u
    exact (Nat.not_even_iff_odd.mpr hu_odd) heu
  have hcop : Nat.Coprime (2 ^ q) u := hcop2.pow_left q
  have hsum_all : ∑ d ∈ n.divisors, d = 2 * n :=
    (Nat.perfect_iff_sum_divisors_eq_two_mul hnpos).mp hperf
  rw [hn_eq] at hsum_all
  have hsum_mul : ∑ d ∈ (2 ^ q * u).divisors, d =
      (∑ d ∈ (2 ^ q).divisors, d) * ∑ d ∈ u.divisors, d :=
    hcop.sum_divisors_mul
  have hsum_pow : ∑ d ∈ (2 ^ q).divisors, d = 2 ^ (q + 1) - 1 := by
    rw [Nat.sum_divisors_prime_pow Nat.prime_two]
    exact sum_range_two_pow q
  let M : ℕ := 2 ^ (q + 1) - 1
  have hpow_ge : 4 ≤ 2 ^ (q + 1) := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hM_ge : 3 ≤ M := by omega
  have hM_add : M + 1 = 2 ^ (q + 1) := by omega
  have heq_main : M * ∑ d ∈ u.divisors, d = 2 ^ (q + 1) * u := by
    have h2 : 2 * (2 ^ q * u) = 2 ^ (q + 1) * u := by
      rw [pow_succ']
      ring
    rw [hsum_mul, hsum_pow] at hsum_all
    rw [hsum_all, h2]
  have hcopM : Nat.Coprime M (2 ^ (q + 1)) := by
    rw [← hM_add]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right M)
  have hMdvd_prod : M ∣ 2 ^ (q + 1) * u := ⟨∑ d ∈ u.divisors, d, heq_main.symm⟩
  have hMdvd : M ∣ u := hcopM.dvd_of_dvd_mul_left hMdvd_prod
  obtain ⟨c, hc⟩ := hMdvd
  have hc_pos : 0 < c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    rw [hc0, mul_zero] at hc
    omega
  have hsum_u : ∑ d ∈ u.divisors, d = u + c := by
    have h1 : M * ∑ d ∈ u.divisors, d = M * (2 ^ (q + 1) * c) := by
      rw [heq_main, hc]
      ring
    have h2 : ∑ d ∈ u.divisors, d = 2 ^ (q + 1) * c :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) h1
    rw [h2, ← hM_add, add_mul, one_mul, hc]
  have hc_eq1 : c = 1 := by
    by_contra hne1
    have hc_gt1 : 1 < c := by omega
    have hc_lt_u : c < u := by
      rw [hc]
      nlinarith
    have hsub : ({1, c, u} : Finset ℕ) ⊆ u.divisors := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Nat.mem_divisors]
      rcases hx with rfl | rfl | rfl
      · exact ⟨one_dvd u, by omega⟩
      · exact ⟨⟨M, by rw [hc, mul_comm]⟩, by omega⟩
      · exact ⟨dvd_refl x, by omega⟩
    have hle : ∑ x ∈ ({1, c, u} : Finset ℕ), x ≤ ∑ x ∈ u.divisors, x :=
      Finset.sum_le_sum_of_subset hsub
    have htriple : ∑ x ∈ ({1, c, u} : Finset ℕ), x = 1 + c + u := by
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_singleton]
      omega
    omega
  have huM : u = M := by rw [hc, hc_eq1, mul_one]
  have hMprime : M.Prime := by
    rw [Nat.prime_def_lt]
    refine ⟨by omega, ?_⟩
    intro d hd_lt hd
    by_contra hne1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
    have hd_gt1 : 1 < d := by omega
    have hsub : ({1, d, M} : Finset ℕ) ⊆ M.divisors := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Nat.mem_divisors]
      rcases hx with rfl | rfl | rfl
      · exact ⟨one_dvd M, by omega⟩
      · exact ⟨hd, by omega⟩
      · exact ⟨dvd_refl M, by omega⟩
    have hle : ∑ x ∈ ({1, d, M} : Finset ℕ), x ≤ ∑ x ∈ M.divisors, x :=
      Finset.sum_le_sum_of_subset hsub
    have htriple : ∑ x ∈ ({1, d, M} : Finset ℕ), x = 1 + d + M := by
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_singleton]
      omega
    rw [huM, hc_eq1] at hsum_u
    omega
  exact ⟨q, hMprime, by rw [hn_eq, huM]⟩

private lemma not_even_perfect_not_dvd_three (p k m : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1)
    (hk4 : k % 4 = 1) (_hcop : Nat.Coprime p m) (_hodd : Odd (p ^ k * m ^ 2))
    (_hperf : Nat.Perfect (p ^ k * m ^ 2)) (hm3 : ¬ 3 ∣ m) (hne6 : m ^ 2 - p ^ k ≠ 6) :
    ¬ (Even (m ^ 2 - p ^ k) ∧ Nat.Perfect (m ^ 2 - p ^ k)) := by
  intro hevperf
  obtain ⟨q, hqprime, hqeq⟩ := even_perfect_euclid_euler hevperf.1 hevperf.2
  have hq0 : q ≠ 0 := by
    intro h0
    subst h0
    have : 2 ^ (0 + 1) - 1 = 1 := by decide
    rw [this] at hqprime
    exact Nat.not_prime_one hqprime
  have hq1 : q ≠ 1 := by
    intro h1
    subst h1
    have : 2 ^ 1 * (2 ^ (1 + 1) - 1) = 6 := by decide
    rw [this] at hqeq
    exact hne6 hqeq
  have hq_ge : 2 ≤ q := by omega
  have hq_even : q % 2 = 0 := by
    by_contra hoddq
    have h2pow : 2 ^ (q + 1) % 3 = 1 := by
      have hhalf : q + 1 = 2 * ((q + 1) / 2) := by omega
      rw [hhalf, pow_mul]
      have h4 : (2 ^ 2) % 3 = 1 := by decide
      rw [Nat.pow_mod, h4, one_pow]
      rfl
    have h2pos : 1 ≤ 2 ^ (q + 1) := Nat.one_le_pow _ _ (by decide)
    have h3dvd : 3 ∣ 2 ^ (q + 1) - 1 := by omega
    have hgt3 : 3 < 2 ^ (q + 1) - 1 := by
      have : 8 ≤ 2 ^ (q + 1) := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have heq3 : 3 = 2 ^ (q + 1) - 1 :=
      (Nat.prime_dvd_prime_iff_eq Nat.prime_three hqprime).mp h3dvd
    omega
  have hN_mod3 : (m ^ 2 - p ^ k) % 3 = 1 := by
    rw [hqeq]
    have hqpow : 2 ^ q % 3 = 1 := by
      have hhalf : q = 2 * (q / 2) := by omega
      rw [hhalf, pow_mul]
      have h4 : (2 ^ 2) % 3 = 1 := by decide
      rw [Nat.pow_mod, h4, one_pow]
      rfl
    have hq1pow : 2 ^ (q + 1) % 3 = 2 := by
      rw [pow_succ, Nat.mul_mod, hqpow]
    have hge2 : 2 ≤ 2 ^ (q + 1) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hmers_mod : (2 ^ (q + 1) - 1) % 3 = 1 := by omega
    rw [Nat.mul_mod, hqpow, hmers_mod]
  have hN_pos : 0 < m ^ 2 - p ^ k := hevperf.2.2
  have hadd : m ^ 2 = p ^ k + (m ^ 2 - p ^ k) := by omega
  have hm2_mod3 : m ^ 2 % 3 = 1 := by
    have hm_mod : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rw [Nat.pow_two, Nat.mul_mod]
    rcases hm_mod with h | h <;> rw [h]
  have hp_ne3 : p ≠ 3 := by omega
  have hp_mod3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have hndvd : ¬ 3 ∣ p := by
      intro hdvd
      exact hp_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hdvd).symm
    omega
  have hpk_mod3 : p ^ k % 3 = 1 ∨ p ^ k % 3 = 2 := by
    rcases hp_mod3 with h1 | h2
    · left
      rw [Nat.pow_mod, h1, one_pow]
      rfl
    · right
      have hk_odd : k = 2 * (k / 2) + 1 := by omega
      rw [hk_odd, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      have hp2 : (p ^ 2) % 3 = 1 := by
        rw [Nat.pow_two, Nat.mul_mod, h2]
      rw [hp2, one_pow, h2]
      rfl
  have hsum_mod : m ^ 2 % 3 = (p ^ k + (m ^ 2 - p ^ k)) % 3 := congrArg (· % 3) hadd
  omega

end OMA.P_mse_4157573_c2_R1_H2

theorem OMA.solution : OMA.R_mse_4157573_c2_R1.H2 :=
  OMA.P_mse_4157573_c2_R1_H2.not_even_perfect_not_dvd_three
