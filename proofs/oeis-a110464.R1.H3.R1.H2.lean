import OMAReductions.R_oeis_a110464_R1_H3_R1

namespace On01A110464

open ArithmeticFunction Finset

private lemma sigma_one_pos {m : ℕ} (hm : 0 < m) : (0 : ℝ) < (sigma 1 m : ℝ) := by
  have h1 : 1 ≤ sigma 1 m := by
    rw [sigma_apply]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Nat.one_mem_divisors.mpr hm.ne') |>.trans' (by simp)
  exact_mod_cast h1

private lemma sigma_one_prime_pow_succ {q e : ℕ} (hq : q.Prime) :
    sigma 1 (q ^ (e + 1)) = 1 + q * sigma 1 (q ^ e) := by
  simp only [sigma_apply, pow_one, Nat.sum_divisors_prime_pow hq]
  rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
  have hsum : (∑ k ∈ Finset.range (e + 1), q ^ (k + 1)) =
      ∑ x ∈ Finset.range (e + 1), q * q ^ x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pow_succ']
  rw [hsum]
  omega

private lemma part_two {n : ℕ} {ε : ℝ} (hε : 0 < ε) (hn_odd : Odd n) (hn1 : 1 < n)
    (hmax : ∀ k : ℕ, Odd k → 1 < k →
      (sigma 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤ (sigma 1 n : ℝ) / (n : ℝ) ^ (1 + ε))
    {q : ℕ} (hq : q.Prime) (hq_odd : Odd q) :
    (sigma 1 (q ^ (n.factorization q + 1)) : ℝ) / (sigma 1 (q ^ n.factorization q) : ℝ) ≤
      (q : ℝ) ^ (1 + ε) := by
  have hn0 : n ≠ 0 := by omega
  set e := n.factorization q
  set m := ordCompl[q] n
  have hm0 : m ≠ 0 := Nat.ordCompl_pos q hn0 |>.ne'
  have hsplit : q ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have hcop : (q ^ e).Coprime m := (Nat.coprime_ordCompl hq hn0).pow_left e
  have hcop1 : (q ^ (e + 1)).Coprime m := (Nat.coprime_ordCompl hq hn0).pow_left (e + 1)
  have hsn : sigma 1 n = sigma 1 (q ^ e) * sigma 1 m := by
    rw [← hsplit]
    exact (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
  have hk_eq : q * n = q ^ (e + 1) * m := by
    rw [← hsplit, pow_succ', mul_assoc]
  have hsk : sigma 1 (q * n) = sigma 1 (q ^ (e + 1)) * sigma 1 m := by
    rw [hk_eq]
    exact (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop1
  have hk_odd : Odd (q * n) := hq_odd.mul hn_odd
  have hq2 : 2 ≤ q := hq.two_le
  have hk1 : 1 < q * n := by nlinarith
  have hle := hmax (q * n) hk_odd hk1
  rw [hsk, hsn] at hle
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpow_mul : ((q : ℝ) * (n : ℝ)) ^ (1 + ε) = (q : ℝ) ^ (1 + ε) * (n : ℝ) ^ (1 + ε) :=
    Real.mul_rpow hq_pos.le hn_pos.le
  simp only [Nat.cast_mul] at hle
  rw [hpow_mul] at hle
  have hsm_pos : (0 : ℝ) < sigma 1 m := sigma_one_pos (Nat.pos_of_ne_zero hm0)
  have hsqe_pos : (0 : ℝ) < sigma 1 (q ^ e) := sigma_one_pos (pow_pos hq.pos e)
  have hqp_pos : (0 : ℝ) < (q : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hq_pos _
  have hnp_pos : (0 : ℝ) < (n : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hn_pos _
  rw [div_le_iff₀ hsqe_pos]
  have hle' : ((sigma 1 (q ^ (e + 1)) : ℝ) * (sigma 1 m : ℝ)) / ((q : ℝ) ^ (1 + ε) * (n : ℝ) ^ (1 + ε)) *
      ((n : ℝ) ^ (1 + ε) / (sigma 1 m : ℝ)) ≤
      ((sigma 1 (q ^ e) : ℝ) * (sigma 1 m : ℝ)) / (n : ℝ) ^ (1 + ε) *
      ((n : ℝ) ^ (1 + ε) / (sigma 1 m : ℝ)) := by
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  have lhs_eq : ((sigma 1 (q ^ (e + 1)) : ℝ) * (sigma 1 m : ℝ)) / ((q : ℝ) ^ (1 + ε) * (n : ℝ) ^ (1 + ε)) *
      ((n : ℝ) ^ (1 + ε) / (sigma 1 m : ℝ)) = (sigma 1 (q ^ (e + 1)) : ℝ) / (q : ℝ) ^ (1 + ε) := by
    field_simp
  have rhs_eq : ((sigma 1 (q ^ e) : ℝ) * (sigma 1 m : ℝ)) / (n : ℝ) ^ (1 + ε) *
      ((n : ℝ) ^ (1 + ε) / (sigma 1 m : ℝ)) = (sigma 1 (q ^ e) : ℝ) := by
    field_simp
  rw [lhs_eq, rhs_eq] at hle'
  exact (div_le_iff₀ hqp_pos).mp hle' |>.trans_eq (mul_comm _ _)

private lemma part_three {n : ℕ} {ε : ℝ} (_hε : 0 < ε) (hn_odd : Odd n) (hn1 : 1 < n)
    (hmax : ∀ k : ℕ, Odd k → 1 < k →
      (sigma 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤ (sigma 1 n : ℝ) / (n : ℝ) ^ (1 + ε))
    {q : ℕ} (hq : q.Prime) (hqn : q ∣ n) (hql : q < n) :
    (q : ℝ) ^ (1 + ε) ≤
      (sigma 1 (q ^ (n.factorization q - 1 + 1)) : ℝ) /
        (sigma 1 (q ^ (n.factorization q - 1)) : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  set e := n.factorization q
  have he1 : 1 ≤ e := hq.factorization_pos_of_dvd hn0 hqn
  have he_eq : e - 1 + 1 = e := by omega
  rw [he_eq]
  set m := ordCompl[q] n
  have hm0 : m ≠ 0 := Nat.ordCompl_pos q hn0 |>.ne'
  have hsplit : q ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have hcop : (q ^ e).Coprime m := (Nat.coprime_ordCompl hq hn0).pow_left e
  have hcop_sub : (q ^ (e - 1)).Coprime m := (Nat.coprime_ordCompl hq hn0).pow_left (e - 1)
  set k := n / q
  have hnk : q * k = n := Nat.mul_div_cancel' hqn
  have hk1 : 1 < k := by
    by_contra! hle
    have : n ≤ q := by rw [← hnk]; nlinarith
    omega
  have hk_odd : Odd k := (Nat.odd_mul.mp (hnk.symm ▸ hn_odd)).2
  have hk_split : k = q ^ (e - 1) * m := by
    have hq0 : q ≠ 0 := hq.ne_zero
    have hmul : q * k = q * (q ^ (e - 1) * m) := by
      rw [hnk, ← hsplit, ← mul_assoc, ← pow_succ', he_eq]
    exact Nat.mul_left_cancel hq.pos hmul
  have hsn : sigma 1 n = sigma 1 (q ^ e) * sigma 1 m := by
    rw [← hsplit]
    exact (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
  have hsk : sigma 1 k = sigma 1 (q ^ (e - 1)) * sigma 1 m := by
    rw [hk_split]
    exact (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_sub
  have hle := hmax k hk_odd hk1
  rw [hsk, hsn] at hle
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hpow_mul : (n : ℝ) ^ (1 + ε) = (q : ℝ) ^ (1 + ε) * (k : ℝ) ^ (1 + ε) := by
    rw [← hnk, Nat.cast_mul, Real.mul_rpow hq_pos.le hk_pos.le]
  simp only [Nat.cast_mul] at hle
  rw [hpow_mul] at hle
  have hsm_pos : (0 : ℝ) < sigma 1 m := sigma_one_pos (Nat.pos_of_ne_zero hm0)
  have hsqe_pos : (0 : ℝ) < sigma 1 (q ^ (e - 1)) := sigma_one_pos (pow_pos hq.pos (e - 1))
  have hqp_pos : (0 : ℝ) < (q : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hq_pos _
  have hkp_pos : (0 : ℝ) < (k : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hk_pos _
  have hle' : ((sigma 1 (q ^ (e - 1)) : ℝ) * (sigma 1 m : ℝ)) / (k : ℝ) ^ (1 + ε) *
      ((k : ℝ) ^ (1 + ε) / (sigma 1 m : ℝ)) ≤
      ((sigma 1 (q ^ e) : ℝ) * (sigma 1 m : ℝ)) / ((q : ℝ) ^ (1 + ε) * (k : ℝ) ^ (1 + ε)) *
      ((k : ℝ) ^ (1 + ε) / (sigma 1 m : ℝ)) := by
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  have lhs_eq : ((sigma 1 (q ^ (e - 1)) : ℝ) * (sigma 1 m : ℝ)) / (k : ℝ) ^ (1 + ε) *
      ((k : ℝ) ^ (1 + ε) / (sigma 1 m : ℝ)) = (sigma 1 (q ^ (e - 1)) : ℝ) := by
    field_simp
  have rhs_eq : ((sigma 1 (q ^ e) : ℝ) * (sigma 1 m : ℝ)) / ((q : ℝ) ^ (1 + ε) * (k : ℝ) ^ (1 + ε)) *
      ((k : ℝ) ^ (1 + ε) / (sigma 1 m : ℝ)) = (sigma 1 (q ^ e) : ℝ) / (q : ℝ) ^ (1 + ε) := by
    field_simp
  rw [lhs_eq, rhs_eq] at hle'
  rw [le_div_iff₀ hsqe_pos, mul_comm]
  exact (le_div_iff₀ hqp_pos).mp hle'

theorem all_n (n : ℕ) (ε : ℝ) (hε : 0 < ε) (hn_odd : Odd n) (hn1 : 1 < n)
    (hmax : ∀ k : ℕ, Odd k → 1 < k →
      (sigma 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤ (sigma 1 n : ℝ) / (n : ℝ) ^ (1 + ε)) :
    3 ∣ n ∧
    (∀ q : ℕ, q.Prime → Odd q →
      (sigma 1 (q ^ (n.factorization q + 1)) : ℝ) / (sigma 1 (q ^ n.factorization q) : ℝ) ≤
        (q : ℝ) ^ (1 + ε)) ∧
    (∀ q : ℕ, q.Prime → q ∣ n → q < n →
      (q : ℝ) ^ (1 + ε) ≤
        (sigma 1 (q ^ (n.factorization q - 1 + 1)) : ℝ) /
          (sigma 1 (q ^ (n.factorization q - 1)) : ℝ)) := by
  have hp2 : ∀ q : ℕ, q.Prime → Odd q →
      (sigma 1 (q ^ (n.factorization q + 1)) : ℝ) / (sigma 1 (q ^ n.factorization q) : ℝ) ≤
        (q : ℝ) ^ (1 + ε) := fun q hq hqo => part_two hε hn_odd hn1 hmax hq hqo
  have hp3 : ∀ q : ℕ, q.Prime → q ∣ n → q < n →
      (q : ℝ) ^ (1 + ε) ≤
        (sigma 1 (q ^ (n.factorization q - 1 + 1)) : ℝ) /
          (sigma 1 (q ^ (n.factorization q - 1)) : ℝ) := fun q hq hqd hql =>
    part_three hε hn_odd hn1 hmax hq hqd hql
  refine ⟨?_, hp2, hp3⟩
  by_contra h3
  have hf3 : n.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd h3
  have h43 := hp2 3 Nat.prime_three (by decide)
  rw [hf3] at h43
  have hs3 : sigma 1 (3 ^ (0 + 1)) = 4 := by decide
  have hs0 : sigma 1 (3 ^ 0) = 1 := by decide
  rw [hs3, hs0] at h43
  norm_num at h43
  have h3p : (3 : ℝ) ^ (1 + ε) = 3 * (3 : ℝ) ^ ε := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  rw [h3p] at h43
  by_cases hnp : n.Prime
  · have hn5 : 5 ≤ n := by
      have hn2 : n ≠ 2 := by intro h; subst h; exact absurd hn_odd (by decide)
      have hn3 : n ≠ 3 := by intro h; subst h; exact h3 (dvd_refl 3)
      have hn4 : n ≠ 4 := by intro h; subst h; exact absurd hn_odd (by decide)
      omega
    have hmax3 := hmax 3 (by decide) (by decide)
    have hsn : sigma 1 n = n + 1 := by
      rw [sigma_apply]
      simpa using hnp.sum_divisors
    have hs3' : sigma 1 3 = 4 := by decide
    rw [hs3', hsn] at hmax3
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnp_eq : (n : ℝ) ^ (1 + ε) = (n : ℝ) * (n : ℝ) ^ ε := by
      rw [Real.rpow_add hn_pos, Real.rpow_one]
    push_cast at hmax3
    rw [h3p, hnp_eq] at hmax3
    have h3e_pos : (0 : ℝ) < (3 : ℝ) ^ ε := Real.rpow_pos_of_pos (by norm_num) ε
    have hne_pos : (0 : ℝ) < (n : ℝ) ^ ε := Real.rpow_pos_of_pos hn_pos ε
    have hcross : (4 : ℝ) * ((n : ℝ) * (n : ℝ) ^ ε) ≤ ((n : ℝ) + 1) * (3 * (3 : ℝ) ^ ε) := by
      have h1 := (div_le_div_iff₀ (by positivity : 0 < (3 : ℝ) * (3 : ℝ) ^ ε) (by positivity : 0 < (n : ℝ) * (n : ℝ) ^ ε)).mp hmax3
      linarith
    have hlt_pow : (3 : ℝ) ^ ε < (n : ℝ) ^ ε :=
      Real.rpow_lt_rpow (by norm_num) (by exact_mod_cast (by omega : 3 < n)) hε
    have hbound : ((n : ℝ) + 1) * (3 * (3 : ℝ) ^ ε) < ((n : ℝ) + 1) * (3 * (n : ℝ) ^ ε) := by
      nlinarith
    have hfinal : (4 * (n : ℝ) - 3 * ((n : ℝ) + 1)) * (n : ℝ) ^ ε < 0 := by linarith
    have hcoeff : (0 : ℝ) < 4 * (n : ℝ) - 3 * ((n : ℝ) + 1) := by
      have : (5 : ℝ) ≤ n := by exact_mod_cast hn5
      linarith
    nlinarith
  · set q := n.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqd : q ∣ n := Nat.minFac_dvd n
    have hql : q < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun h => hnp (h ▸ hq))
    have hq_odd : Odd q := hn_odd.of_dvd_nat hqd
    have hq5 : 5 ≤ q := by
      have hq2 : q ≠ 2 := fun h => absurd (h ▸ hq_odd) (by decide)
      have hq3 : q ≠ 3 := fun h => h3 (h ▸ hqd)
      have hq4 : q ≠ 4 := fun h => absurd (h ▸ hq_odd) (by decide)
      have := hq.two_le
      omega
    have hlow := hp3 q hq hqd hql
    set e := n.factorization q
    have he1 : 1 ≤ e := hq.factorization_pos_of_dvd (by omega) hqd
    have he_eq : e - 1 + 1 = e := by omega
    have hs_eq : sigma 1 (q ^ (e - 1 + 1)) = 1 + q * sigma 1 (q ^ (e - 1)) :=
      sigma_one_prime_pow_succ hq
    have hs_ge : 1 ≤ sigma 1 (q ^ (e - 1)) := by
      have : (0 : ℝ) < sigma 1 (q ^ (e - 1)) := sigma_one_pos (pow_pos hq.pos _)
      exact_mod_cast (by
        rw [sigma_apply]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Nat.one_mem_divisors.mpr (pow_pos hq.pos _).ne') |>.trans' (by simp))
    have hs_le : sigma 1 (q ^ (e - 1 + 1)) ≤ (q + 1) * sigma 1 (q ^ (e - 1)) := by
      rw [hs_eq]
      nlinarith
    have hdiv_le : (sigma 1 (q ^ (e - 1 + 1)) : ℝ) / (sigma 1 (q ^ (e - 1)) : ℝ) ≤ (q : ℝ) + 1 := by
      have hsp : (0 : ℝ) < sigma 1 (q ^ (e - 1)) := sigma_one_pos (pow_pos hq.pos _)
      rw [div_le_iff₀ hsp]
      exact_mod_cast hs_le
    have hq_pow_le := hlow.trans hdiv_le
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq.pos
    have hqp_eq : (q : ℝ) ^ (1 + ε) = (q : ℝ) * (q : ℝ) ^ ε := by
      rw [Real.rpow_add hq_pos, Real.rpow_one]
    rw [hqp_eq] at hq_pow_le
    have hlt_pow : (3 : ℝ) ^ ε < (q : ℝ) ^ ε :=
      Real.rpow_lt_rpow (by norm_num) (by exact_mod_cast (by omega : 3 < q)) hε
    have hq_real : (5 : ℝ) ≤ q := by exact_mod_cast hq5
    have h1 : (4 : ℝ) * (q : ℝ) ≤ 3 * (3 : ℝ) ^ ε * (q : ℝ) := by nlinarith
    have h2 : 3 * (3 : ℝ) ^ ε * (q : ℝ) < 3 * ((q : ℝ) * (q : ℝ) ^ ε) := by nlinarith
    have h3' : 3 * ((q : ℝ) * (q : ℝ) ^ ε) ≤ 3 * ((q : ℝ) + 1) := by nlinarith
    linarith

end On01A110464

theorem OMA.solution : OMA.R_oeis_a110464_R1_H3_R1.H2 :=
  fun n _ ε hε hn_odd hn1 hmax => On01A110464.all_n n ε hε hn_odd hn1 hmax
