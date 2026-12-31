import OMAReductions.R_mo_337981_R2_H2_R1_H1_R1

/-
Compare the second moment at the smaller prime power with the variance
at the larger. It suffices to use adjacent exponents by strict variance
growth along multiples. The larger power is then at least six times the
smaller, except for the pair 2 and 9. The endpoint inequality suffices
in the separated case, and the exceptional pair is evaluated exactly.
-/

open ArithmeticFunction OMA.S_mo_337981 OMA.R_mo_337981_R2 Finset

namespace OrderedPowers

private theorem count_pos {n : ℕ} (hn : 0 < n) : 0 < n.divisors.card :=
  card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hn.ne'⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/mo-337981.R1.H2.R1.lean#L143-L155 (via LTS Wiki)
theorem endpoint_bound {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℚ) - 1)^2 ≤ 2 * n.divisors.card * divisorVariance n := by
  let μ : ℚ := (∑ d ∈ n.divisors, (d : ℚ)) / n.divisors.card
  have hne : n ≠ 1 := by omega
  have hpair : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    simp [Finset.insert_subset_iff, Nat.mem_divisors, show n ≠ 0 by omega]
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => ((d : ℚ) - μ)^2)
    hpair (fun i _ _ => sq_nonneg _)
  rw [Finset.sum_insert (by simpa using Ne.symm hne), Finset.sum_singleton, Nat.cast_one] at h
  have hc : (n.divisors.card : ℚ) ≠ 0 := by exact_mod_cast (count_pos (by omega : 0 < n)).ne'
  change _ ≤ 2 * (n.divisors.card : ℚ) * ((∑ d ∈ n.divisors, ((d : ℚ) - μ)^2) / n.divisors.card)
  rw [mul_assoc, mul_div_cancel₀ _ hc]
  nlinarith [sq_nonneg ((n : ℚ) + 1 - 2 * μ)]

private theorem prime_count {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 0 (p ^ e) = e + 1 := by
  rw [sigma_apply_prime_pow hp]
  simp

private theorem prime_second_bound {p : ℕ} (hp : p.Prime) (e : ℕ) :
    3 * sigma 2 (p^e) ≤ 4 * (p^e)^2 := by
  rw [sigma_apply_prime_pow hp]
  induction e with
  | zero => simp
  | succ e ih =>
    have hsq : 4 ≤ p^2 := Nat.pow_le_pow_left hp.two_le 2
    have hle : 4 * (p^e)^2 ≤ (p^(e+1))^2 := by
      rw [pow_succ p e, mul_pow, mul_comm 4]
      exact Nat.mul_le_mul_left _ hsq
    rw [sum_range_succ, pow_mul]
    omega

private theorem separated {p y e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hcard : y.divisors.card = e+2) (hfar : 6 * p^e ≤ y) :
    (sigma 2 (p^e) : ℚ) / sigma 0 (p^e) / (p^e : ℕ) < divisorVariance y / y := by
  let x := p^e
  have hx : 0 < x := pow_pos hp.pos _
  have hy : 6 ≤ y := (Nat.le_mul_of_pos_right 6 hx).trans hfar
  have hy' : (6 : ℚ) ≤ y := by exact_mod_cast hy
  have hx' : (0 : ℚ) < x := by exact_mod_cast hx
  have he' : (1 : ℚ) ≤ e := by exact_mod_cast he
  have hfar' : 6 * (x : ℚ) ≤ y := by exact_mod_cast hfar
  have hsmall : 3 * (sigma 2 x : ℚ) ≤ 4 * (x : ℚ)^2 := by
    exact_mod_cast prime_second_bound hp e
  have hlarge := endpoint_bound (show 2 ≤ y by omega)
  rw [hcard, Nat.cast_add, Nat.cast_ofNat] at hlarge
  have hlow : (y : ℚ)^2 < 3 * (e + 2 : ℚ) * divisorVariance y := by
    have hgap : 2 * (y : ℚ)^2 < 3 * (y - 1 : ℚ)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hy') (Nat.cast_nonneg (α := ℚ) y)]
    linarith only [hgap,hlarge]
  change (sigma 2 x : ℚ) / sigma 0 (p^e) / x < _
  rw [prime_count hp,Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ 4 * (x : ℚ) / (3 * (e + 1 : ℚ)) := by
      field_simp
      linarith only [hsmall]
    _ ≤ 2 * (x : ℚ) / (e + 2 : ℚ) := by
      field_simp
      linarith only [he']
    _ ≤ (y : ℚ) / (3 * (e + 2 : ℚ)) := by
      field_simp
      linarith only [hfar']
    _ < _ := by
      have hy0 : (0 : ℚ) < y := by linarith
      field_simp
      linarith only [hlow]

private theorem power_gap {p q : ℕ} (hpq : p < q) {k : ℕ} (hg : 6 * p^k ≤ q^(k+1))
    (e : ℕ) (hke : k ≤ e) : 6 * p^e ≤ q^(e+1) := by
  induction e, hke using Nat.le_induction with
  | base => exact hg
  | succ e _ ih =>
    rw [pow_succ p, ← mul_assoc, pow_succ q (e+1)]
    exact Nat.mul_le_mul ih hpq.le

private theorem adjacent {p q e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (he : 0 < e) :
    (sigma 2 (p^e) : ℚ) / sigma 0 (p^e) / (p^e : ℕ) <
      divisorVariance (q^(e+1)) / (q^(e+1) : ℕ) := by
  have hcard : (q^(e+1)).divisors.card = e + 2 := by
    rw [← sigma_zero_apply, prime_count hq]
  by_cases hq5 : 5 ≤ q
  · have hgap : 6 * p^1 ≤ q^(1+1) := by
      rw [pow_one,show 1 + 1 = 2 by decide,sq]
      rcases eq_or_lt_of_le hq5 with rfl | h
      · omega
      exact Nat.mul_le_mul h hpq.le
    exact separated hp he hcard (power_gap hpq hgap e he)
  have hp2 := hp.two_le
  have hq4 : q ≠ 4 := by intro h; subst q; norm_num at hq
  have hq3 : q = 3 := by omega
  have hp' : p = 2 := by omega
  subst q p
  by_cases he1 : e = 1
  · subst e
    rw [variance_formula _ (by decide), sigma_apply_prime_pow hp, sigma_apply_prime_pow hp,
      sigma_apply_prime_pow hq, sigma_apply_prime_pow hq, sigma_apply_prime_pow hq]
    norm_num [sum_range_succ]
  exact separated hp he hcard (power_gap hpq (k:=2) (by decide) e (by omega))

private theorem monotone {q i j : ℕ} (hq : q.Prime) (hij : i ≤ j) :
    divisorVariance (q^i) / (q^i : ℕ) ≤ divisorVariance (q^j) / (q^j : ℕ) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine ih.trans ?_
    have hq0 := hq.pos
    have h := variance_growth (pow_pos hq0 j) hq.one_lt
    rw [pow_succ q j, Nat.cast_mul, mul_comm ((q^j : ℕ) : ℚ), ← div_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact h.le)

theorem ordered (p q e f : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (he : 0 < e) (hef : e < f) :
    (sigma 2 (p^e) : ℚ) / sigma 0 (p^e) / (p^e : ℕ) <
      divisorVariance (q^f) / (q^f : ℕ) :=
  (adjacent hp hq hpq he).trans_le (monotone hq hef)

end OrderedPowers

theorem OMA.solution : OMA.R_mo_337981_R2_H2_R1_H1_R1.H3 := by
  exact OrderedPowers.ordered
