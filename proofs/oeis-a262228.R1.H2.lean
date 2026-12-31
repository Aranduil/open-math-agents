import OMAReductions.R_oeis_a262228_R1

-- Credit: @ordinarybob

/-!
# Proof of oeis-a262228.R1.H2

We prove the real-analytic growth lemma for the recurrence
`x (k + 1) = x k * (x k + g k + 1) / g k` under `1 ≤ x k`, `0 < g k ≤ (log (x k) + 2)^C`,
and `1 ≤ ∏_{j ≤ k} g j`.

1. Using `Real.pow_div_factorial_le_exp`, we obtain both a uniform linear bound
   `(log t + 2)^C ≤ M_C * t` for all `t ≥ 1` and the eventual fourth-root bound
   `((log t + 2)^C)^4 ≤ t` for `t ≥ exp K_big`.
2. Letting `a k = log (x k) / 2^k`, the recurrence telescopes to `a k = a 0 + A k - B k`
   where `A k = ∑_{j < k} log (1 + (g j + 1) / x j) / 2^(j + 1)` is monotone and bounded
   above by `M_C + 1`, and `B k = S k / 2^k + ∑_{j < k} S j / 2^(j + 1)` by summation by
   parts with `S k = ∑_{j < k} log (g j) ≥ 0`.
3. Nonnegativity of `B k` gives `log (x k) ≤ K_1 * 2^k`, whence `log (g k) ≤ C * (K_2 + k)`
   and `S k ≤ C * k * (K_2 + k)`. Hence `S k / 2^k → 0`, `∑ S j / 2^(j+1)` converges,
   and `a k → L`.
4. Unboundedness of `x` yields `K₀` beyond which `log (x (K₀ + m)) ≥ (7 / 4)^m`, which
   overwhelms the linear tail `C * (K_2 + K₁ + 1)` of `B` and gives `L > 0`.
5. Finally, `0 ≤ (log (x k + g k) - log (x k)) / 2^k ≤ M_C / 2^k → 0`, so
   `log (x k + g k) / 2^k → L`.
-/

namespace OMA.P_oeis_a262228_R1_H2

open Filter Finset

private lemma polylog_le_linear (C : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 1 ≤ t → (Real.log t + 2) ^ C ≤ M * t := by
  refine ⟨(C.factorial : ℝ) * Real.exp 2, by positivity, ?_⟩
  intro t ht
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht
  have hy : 0 ≤ Real.log t + 2 := by linarith
  have hexp := Real.pow_div_factorial_le_exp (Real.log t + 2) hy C
  have hfac_pos : (0 : ℝ) < (C.factorial : ℝ) := by positivity
  have h1 : (Real.log t + 2) ^ C ≤ (C.factorial : ℝ) * Real.exp (Real.log t + 2) := by
    rwa [div_le_iff₀ hfac_pos, mul_comm] at hexp
  have ht_pos : 0 < t := by linarith
  have h2 : Real.exp (Real.log t + 2) = t * Real.exp 2 := by
    rw [Real.exp_add, Real.exp_log ht_pos]
  rw [h2] at h1
  linarith

private lemma polylog_fourth_le (C : ℕ) :
    ∃ T0 : ℝ, 1 ≤ T0 ∧ ∀ t : ℝ, T0 ≤ t → ((Real.log t + 2) ^ C) ^ 4 ≤ t := by
  let K : ℝ := (4 : ℝ) ^ (4 * C + 4) * ((C + 1).factorial : ℝ) ^ 4 * Real.exp 2
  have hK_pos : 0 < K := by dsimp [K]; positivity
  refine ⟨Real.exp K, by exact Real.one_le_exp hK_pos.le, ?_⟩
  intro t ht
  have ht1 : 1 ≤ t := (Real.one_le_exp hK_pos.le).trans ht
  have ht_pos : 0 < t := by linarith
  have hlog_ge : K ≤ Real.log t := by
    have := Real.log_le_log (Real.exp_pos K) ht
    rwa [Real.log_exp] at this
  set y : ℝ := Real.log t + 2
  have hy_ge_K : K ≤ y := by dsimp [y]; linarith
  have hy_ge1 : 1 ≤ y := by
    have : 0 ≤ Real.log t := Real.log_nonneg ht1
    dsimp [y]; linarith
  have hy4_nn : 0 ≤ y / 4 := by linarith
  have hexp := Real.pow_div_factorial_le_exp (y / 4) hy4_nn (C + 1)
  have hfac_pos : (0 : ℝ) < ((C + 1).factorial : ℝ) := by positivity
  have h1 : (y / 4) ^ (C + 1) ≤ ((C + 1).factorial : ℝ) * Real.exp (y / 4) := by
    rwa [div_le_iff₀ hfac_pos, mul_comm] at hexp
  have hpow4 : ((y / 4) ^ (C + 1)) ^ 4 ≤ (((C + 1).factorial : ℝ) * Real.exp (y / 4)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) h1 4
  have hlhs : ((y / 4) ^ (C + 1)) ^ 4 = y ^ (4 * C + 4) / (4 : ℝ) ^ (4 * C + 4) := by
    rw [← pow_mul, div_pow]
    congr 1 <;> ring
  have hrhs : (((C + 1).factorial : ℝ) * Real.exp (y / 4)) ^ 4 =
      ((C + 1).factorial : ℝ) ^ 4 * (t * Real.exp 2) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have h4y : (4 : ℕ) * (y / 4) = Real.log t + 2 := by dsimp [y]; ring
    rw [h4y, Real.exp_add, Real.exp_log ht_pos]
  rw [hlhs, hrhs] at hpow4
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ (4 * C + 4) := by positivity
  have h2 : y ^ (4 * C + 4) ≤ K * t := by
    have := (div_le_iff₀ h4pos).mp hpow4
    dsimp [K]
    linarith
  have hy_pow_ge : y ^ (4 * C) * K ≤ y ^ (4 * C + 4) := by
    have h3 : y ^ (4 * C + 4) = y ^ (4 * C) * y * y ^ 3 := by ring
    have hy3 : 1 ≤ y ^ 3 := one_le_pow₀ hy_ge1
    have h4 : y ^ (4 * C) * K ≤ y ^ (4 * C) * y :=
      mul_le_mul_of_nonneg_left hy_ge_K (by positivity)
    calc
      y ^ (4 * C) * K ≤ y ^ (4 * C) * y := h4
      _ = y ^ (4 * C) * y * 1 := (mul_one _).symm
      _ ≤ y ^ (4 * C) * y * y ^ 3 := mul_le_mul_of_nonneg_left hy3 (by positivity)
      _ = y ^ (4 * C + 4) := h3.symm
  have h5 : K * y ^ (4 * C) ≤ K * t := by linarith
  have h6 : y ^ (4 * C) ≤ t := le_of_mul_le_mul_left h5 hK_pos
  have h7 : ((Real.log t + 2) ^ C) ^ 4 = y ^ (4 * C) := by
    dsimp [y]; rw [← pow_mul, mul_comm]
  rw [h7]
  exact h6

private lemma sum_half_pow_le (k : ℕ) :
    ∑ j ∈ Finset.range k, ((1 : ℝ) / 2) ^ (j + 1) ≤ 1 := by
  have h : ∑ j ∈ Finset.range k, ((1 : ℝ) / 2) ^ (j + 1) = 1 - ((1 : ℝ) / 2) ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ k := by positivity
  linarith

private lemma sq_le_sixteen_mul_three_halves_pow (n : ℕ) :
    (n : ℝ) ^ 2 ≤ 16 * ((3 : ℝ) / 2) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases h5 : n < 5
    · interval_cases n <;> norm_num
    · have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 5 ≤ n by omega)
      have hstep : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((3 : ℝ) / 2) * (n : ℝ) ^ 2 := by
        push_cast
        nlinarith
      calc
        ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((3 : ℝ) / 2) * (n : ℝ) ^ 2 := hstep
        _ ≤ ((3 : ℝ) / 2) * (16 * ((3 : ℝ) / 2) ^ n) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 16 * ((3 : ℝ) / 2) ^ (n + 1) := by rw [pow_succ]; ring

private lemma sum_three_quarters_pow_le (k : ℕ) :
    ∑ j ∈ Finset.range k, ((3 : ℝ) / 4) ^ j ≤ 4 := by
  have h : ∑ j ∈ Finset.range k, ((3 : ℝ) / 4) ^ j = 4 - 4 * ((3 : ℝ) / 4) ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have : (0 : ℝ) ≤ 4 * ((3 : ℝ) / 4) ^ k := by positivity
  linarith

private lemma sq_le_seven_quarters_pow {m : ℕ} (hm : 8 ≤ m) :
    (m : ℝ) ^ 2 ≤ ((7 : ℝ) / 4) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm8 : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hstep : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((7 : ℝ) / 4) * (m : ℝ) ^ 2 := by
      push_cast
      nlinarith
    calc
      ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((7 : ℝ) / 4) * (m : ℝ) ^ 2 := hstep
      _ ≤ ((7 : ℝ) / 4) * ((7 : ℝ) / 4) ^ m := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = ((7 : ℝ) / 4) ^ (m + 1) := by rw [pow_succ, mul_comm]

private lemma sum_by_parts_half (f : ℕ → ℝ) (k : ℕ) :
    let S := fun n => ∑ j ∈ Finset.range n, f j
    ∑ j ∈ Finset.range k, f j / (2 : ℝ) ^ (j + 1) =
      S k / (2 : ℝ) ^ k + ∑ j ∈ Finset.range k, S j / (2 : ℝ) ^ (j + 1) := by
  intro S
  induction k with
  | zero => simp [S]
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hSk : S (k + 1) = S k + f k := Finset.sum_range_succ f k
    rw [hSk, pow_succ]
    ring

private lemma linear_tail_sum (K2 : ℝ) (K1 k : ℕ) (hk : K1 ≤ k) :
    ∑ j ∈ Finset.Ico K1 k, (K2 + (j : ℝ)) / (2 : ℝ) ^ (j + 1) =
      (K2 + (K1 : ℝ) + 1) / (2 : ℝ) ^ K1 - (K2 + (k : ℝ) + 1) / (2 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsplit : Finset.Ico K1 (k + 1) = insert k (Finset.Ico K1 k) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : k ∉ Finset.Ico K1 k := by simp
    rw [hsplit, Finset.sum_insert hnot, ih]
    push_cast
    rw [pow_succ]
    ring

theorem main_proof : OMA.R_oeis_a262228_R1.H2 := by
  intro C x g hx1 hg0 hrec hg_up hprod
  obtain ⟨MC, hMC_pos, hMC⟩ := polylog_le_linear C
  obtain ⟨T0, _, hT0⟩ := polylog_fourth_le C
  -- Define normalized sequence and partial sums
  let a : ℕ → ℝ := fun k => Real.log (x k) / (2 : ℝ) ^ k
  let e : ℕ → ℝ := fun k => Real.log (1 + (g k + 1) / x k)
  let A : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, e j / (2 : ℝ) ^ (j + 1)
  let S : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, Real.log (g j)
  let B : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, Real.log (g j) / (2 : ℝ) ^ (j + 1)
  have hx_pos : ∀ k, 0 < x k := fun k => by linarith [hx1 k]
  have he_nn : ∀ k, 0 ≤ e k := fun k => by
    dsimp [e]
    apply Real.log_nonneg
    have h1 : 0 < (g k + 1) / x k := div_pos (by linarith [hg0 k]) (hx_pos k)
    linarith
  have he_le : ∀ k, e k ≤ MC + 1 := fun k => by
    dsimp [e]
    have hpos : 0 < 1 + (g k + 1) / x k := by
      have : 0 < (g k + 1) / x k := div_pos (by linarith [hg0 k]) (hx_pos k)
      linarith
    have h1 : Real.log (1 + (g k + 1) / x k) ≤ (g k + 1) / x k := by
      linarith [Real.log_le_sub_one_of_pos hpos]
    have h2 : g k ≤ MC * x k := (hg_up k).trans (hMC (x k) (hx1 k))
    have h3 : (g k + 1) / x k ≤ MC + 1 := by
      rw [div_le_iff₀ (hx_pos k)]
      linarith [hx1 k]
    exact h1.trans h3
  have ha_step : ∀ k, a (k + 1) - a k = e k / (2 : ℝ) ^ (k + 1) - Real.log (g k) / (2 : ℝ) ^ (k + 1) := by
    intro k
    have hfac : x (k + 1) = (x k * x k * (1 + (g k + 1) / x k)) / g k := by
      rw [hrec k]
      have hxne : x k ≠ 0 := (hx_pos k).ne'
      have hgne : g k ≠ 0 := (hg0 k).ne'
      field_simp [hxne, hgne]
      ring
    have hpos1 : 0 < 1 + (g k + 1) / x k := by
      have : 0 < (g k + 1) / x k := div_pos (by linarith [hg0 k]) (hx_pos k)
      linarith
    have hxp : 0 < x k := hx_pos k
    have hgp : 0 < g k := hg0 k
    have hlog : Real.log (x (k + 1)) = 2 * Real.log (x k) + e k - Real.log (g k) := by
      rw [hfac, Real.log_div (by positivity) hgp.ne',
          Real.log_mul (by positivity) hpos1.ne', Real.log_mul hxp.ne' hxp.ne']
      dsimp [e]
      ring
    dsimp [a]
    rw [hlog, pow_succ]
    ring
  have ha_eq : ∀ k, a k = a 0 + A k - B k := by
    intro k
    induction k with
    | zero => simp [A, B]
    | succ k ih =>
      have hs := ha_step k
      have hA : A (k + 1) = A k + e k / (2 : ℝ) ^ (k + 1) := Finset.sum_range_succ _ k
      have hB : B (k + 1) = B k + Real.log (g k) / (2 : ℝ) ^ (k + 1) := Finset.sum_range_succ _ k
      linarith
  have hS_nn : ∀ k, 0 ≤ S k := by
    intro k
    cases k with
    | zero => simp [S]
    | succ m =>
      dsimp [S]
      have hlogp : Real.log (∏ j ∈ Finset.range (m + 1), g j) =
          ∑ j ∈ Finset.range (m + 1), Real.log (g j) :=
        Real.log_prod fun j _ => (hg0 j).ne'
      rw [← hlogp]
      exact Real.log_nonneg (hprod m)
  have hB_parts : ∀ k, B k = S k / (2 : ℝ) ^ k + ∑ j ∈ Finset.range k, S j / (2 : ℝ) ^ (j + 1) :=
    fun k => sum_by_parts_half (fun j => Real.log (g j)) k
  have hB_nn : ∀ k, 0 ≤ B k := fun k => by
    rw [hB_parts k]
    refine add_nonneg (div_nonneg (hS_nn k) (by positivity)) ?_
    exact Finset.sum_nonneg fun j _ => div_nonneg (hS_nn j) (by positivity)
  have hA_le : ∀ k, A k ≤ MC + 1 := fun k => by
    dsimp [A]
    calc
      ∑ j ∈ Finset.range k, e j / (2 : ℝ) ^ (j + 1)
          ≤ ∑ j ∈ Finset.range k, (MC + 1) * ((1 : ℝ) / 2) ^ (j + 1) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [one_div, inv_pow, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (he_le j) (by positivity)
      _ = (MC + 1) * ∑ j ∈ Finset.range k, ((1 : ℝ) / 2) ^ (j + 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ (MC + 1) * 1 := mul_le_mul_of_nonneg_left (sum_half_pow_le k) (by linarith)
      _ = MC + 1 := mul_one _
  -- Upper bound log (x k) ≤ K1 * 2^k and hence log (g k) ≤ C * (K2 + k)
  let K1 : ℝ := max 1 (a 0 + MC + 1)
  have hK1_ge1 : 1 ≤ K1 := le_max_left _ _
  have hlogx_le : ∀ k, Real.log (x k) ≤ K1 * (2 : ℝ) ^ k := fun k => by
    have hak : a k ≤ K1 := by
      have h1 : a k ≤ a 0 + MC + 1 := by linarith [ha_eq k, hA_le k, hB_nn k]
      exact h1.trans (le_max_right _ _)
    dsimp [a] at hak
    exact (div_le_iff₀ (by positivity)).mp hak
  let K2 : ℝ := Real.log (K1 + 2) + 1
  have hK2_ge1 : 1 ≤ K2 := by
    have : 0 ≤ Real.log (K1 + 2) := Real.log_nonneg (by linarith)
    dsimp [K2]; linarith
  have hlogg_le : ∀ k, Real.log (g k) ≤ (C : ℝ) * (K2 + (k : ℝ)) := fun k => by
    have h1 : Real.log (x k) + 2 ≤ (K1 + 2) * (2 : ℝ) ^ k := by
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith [hlogx_le k]
    have h2 : g k ≤ ((K1 + 2) * (2 : ℝ) ^ k) ^ C :=
      (hg_up k).trans (pow_le_pow_left₀ (by linarith [Real.log_nonneg (hx1 k)]) h1 C)
    have h3 : Real.log (g k) ≤ Real.log (((K1 + 2) * (2 : ℝ) ^ k) ^ C) :=
      Real.log_le_log (hg0 k) h2
    have h4 : Real.log (((K1 + 2) * (2 : ℝ) ^ k) ^ C) =
        (C : ℝ) * (Real.log (K1 + 2) + (k : ℝ) * Real.log 2) := by
      rw [Real.log_pow, Real.log_mul (by linarith) (by positivity), Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have h5 : Real.log (K1 + 2) + (k : ℝ) * Real.log 2 ≤ K2 + (k : ℝ) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 hk_nn
      dsimp [K2]; linarith
    have hC_nn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
    calc
      Real.log (g k) ≤ (C : ℝ) * (Real.log (K1 + 2) + (k : ℝ) * Real.log 2) := h4 ▸ h3
      _ ≤ (C : ℝ) * (K2 + (k : ℝ)) := mul_le_mul_of_nonneg_left h5 hC_nn
  have hS_le : ∀ k, S k ≤ (C : ℝ) * (K2 + 1) * (k : ℝ) ^ 2 := fun k => by
    dsimp [S]
    calc
      ∑ j ∈ Finset.range k, Real.log (g j)
          ≤ ∑ _j ∈ Finset.range k, (C : ℝ) * (K2 + (k : ℝ)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_range.mp hj)
        exact (hlogg_le j).trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg C))
      _ = (k : ℝ) * ((C : ℝ) * (K2 + (k : ℝ))) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (C : ℝ) * (K2 + 1) * (k : ℝ) ^ 2 := by
        cases k with
        | zero => simp
        | succ m =>
          have hk1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
          have h1 : K2 + ((m + 1 : ℕ) : ℝ) ≤ (K2 + 1) * ((m + 1 : ℕ) : ℝ) := by nlinarith
          have h2 : (C : ℝ) * (K2 + ((m + 1 : ℕ) : ℝ)) ≤ (C : ℝ) * ((K2 + 1) * ((m + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 hC0
          have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
          linarith [show ((m + 1 : ℕ) : ℝ) * ((C : ℝ) * ((K2 + 1) * ((m + 1 : ℕ) : ℝ))) =
            (C : ℝ) * (K2 + 1) * ((m + 1 : ℕ) : ℝ) ^ 2 by ring]
  -- Convergence of A, S k / 2^k → 0, and convergence of ∑ S j / 2^(j+1)
  have hA_mono : Monotone A := monotone_nat_of_le_succ fun k => by
    dsimp [A]; rw [Finset.sum_range_succ]
    have : 0 ≤ e k / (2 : ℝ) ^ (k + 1) := div_nonneg (he_nn k) (by positivity)
    linarith
  have hA_bdd : BddAbove (Set.range A) := ⟨MC + 1, by rintro _ ⟨k, rfl⟩; exact hA_le k⟩
  have hA_tend : Tendsto A atTop (nhds (⨆ k, A k)) := tendsto_atTop_ciSup hA_mono hA_bdd
  have hS_div_le : ∀ k, S k / (2 : ℝ) ^ k ≤
      (16 * (C : ℝ) * (K2 + 1)) * ((3 : ℝ) / 4) ^ k := fun k => by
    have h1 := hS_le k
    have h2 := sq_le_sixteen_mul_three_halves_pow k
    have hC0 : (0 : ℝ) ≤ (C : ℝ) * (K2 + 1) := by
      have : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
      nlinarith
    calc
      S k / (2 : ℝ) ^ k ≤ ((C : ℝ) * (K2 + 1) * (k : ℝ) ^ 2) / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ ((C : ℝ) * (K2 + 1) * (16 * ((3 : ℝ) / 2) ^ k)) / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC0) (by positivity)
      _ = (16 * (C : ℝ) * (K2 + 1)) * ((3 : ℝ) / 4) ^ k := by
        have h34 : ((3 : ℝ) / 2) ^ k / (2 : ℝ) ^ k = ((3 : ℝ) / 4) ^ k := by
          rw [← div_pow]; norm_num
        rw [mul_div_assoc, ← h34]; ring
  have hS_tend : Tendsto (fun k => S k / (2 : ℝ) ^ k) atTop (nhds 0) := by
    refine squeeze_zero (fun k => div_nonneg (hS_nn k) (by positivity)) hS_div_le ?_
    have hpow : Tendsto (fun k => ((3 : ℝ) / 4) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using hpow.const_mul (16 * (C : ℝ) * (K2 + 1))
  let Tsum : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, S j / (2 : ℝ) ^ (j + 1)
  have hT_mono : Monotone Tsum := monotone_nat_of_le_succ fun k => by
    dsimp [Tsum]; rw [Finset.sum_range_succ]
    have : 0 ≤ S k / (2 : ℝ) ^ (k + 1) := div_nonneg (hS_nn k) (by positivity)
    linarith
  have hT_bdd : BddAbove (Set.range Tsum) := by
    refine ⟨32 * (C : ℝ) * (K2 + 1), ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp [Tsum]
    calc
      ∑ j ∈ Finset.range k, S j / (2 : ℝ) ^ (j + 1)
          ≤ ∑ j ∈ Finset.range k, (8 * (C : ℝ) * (K2 + 1)) * ((3 : ℝ) / 4) ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hj := hS_div_le j
        rw [pow_succ, ← div_div]
        linarith
      _ = (8 * (C : ℝ) * (K2 + 1)) * ∑ j ∈ Finset.range k, ((3 : ℝ) / 4) ^ j :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ (8 * (C : ℝ) * (K2 + 1)) * 4 := by
        have hnn : 0 ≤ 8 * (C : ℝ) * (K2 + 1) := by
          have : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C; nlinarith
        exact mul_le_mul_of_nonneg_left (sum_three_quarters_pow_le k) hnn
      _ = 32 * (C : ℝ) * (K2 + 1) := by ring
  have hT_tend : Tendsto Tsum atTop (nhds (⨆ k, Tsum k)) := tendsto_atTop_ciSup hT_mono hT_bdd
  have hB_tend : Tendsto B atTop (nhds (⨆ k, Tsum k)) := by
    have hBeq : B = fun k => S k / (2 : ℝ) ^ k + Tsum k := funext hB_parts
    rw [hBeq]
    simpa using hS_tend.add hT_tend
  let L : ℝ := a 0 + (⨆ k, A k) - (⨆ k, Tsum k)
  have ha_tend : Tendsto a atTop (nhds L) := by
    have haeq : a = fun k => a 0 + A k - B k := funext ha_eq
    rw [haeq]
    exact (tendsto_const_nhds.add hA_tend).sub hB_tend
  -- Prove 0 < L via unboundedness of x and (7/4)^m growth of log (x (K0 + m))
  have hx_step : ∀ k, x k + 2 / g k ≤ x (k + 1) := fun k => by
    rw [hrec k]
    have h1 : x k * (x k + g k + 1) / g k - x k = x k * (x k + 1) / g k := by
      have hgne : g k ≠ 0 := (hg0 k).ne'
      field_simp [hgne]; ring
    have h2 : 2 ≤ x k * (x k + 1) := by nlinarith [hx1 k]
    have h3 : 2 / g k ≤ x k * (x k + 1) / g k := div_le_div_of_nonneg_right h2 (hg0 k).le
    linarith
  have hx_mono : Monotone x := monotone_nat_of_le_succ fun k => by
    have : 0 < 2 / g k := div_pos (by norm_num) (hg0 k)
    linarith [hx_step k]
  have hx_unbdd : ∀ M : ℝ, ∃ k : ℕ, M ≤ x k := by
    intro M
    by_contra hnot
    push Not at hnot
    let M' : ℝ := max 1 M
    have hM'1 : 1 ≤ M' := le_max_left _ _
    have hxM' : ∀ k, x k ≤ M' := fun k => (le_of_lt (hnot k)).trans (le_max_right _ _)
    let G0 : ℝ := (Real.log M' + 2) ^ C
    have hG0_pos : 0 < G0 := by
      have : 0 ≤ Real.log M' := Real.log_nonneg hM'1
      dsimp [G0]; positivity
    have hstep_c : ∀ k, x k + 2 / G0 ≤ x (k + 1) := fun k => by
      have hgk : g k ≤ G0 := by
        have hl : Real.log (x k) ≤ Real.log M' := Real.log_le_log (hx_pos k) (hxM' k)
        exact (hg_up k).trans (pow_le_pow_left₀ (by linarith [Real.log_nonneg (hx1 k)]) (by linarith) C)
      have hdiv : 2 / G0 ≤ 2 / g k := div_le_div_of_nonneg_left (by norm_num) (hg0 k) hgk
      linarith [hx_step k]
    have hlin : ∀ k : ℕ, x 0 + (k : ℝ) * (2 / G0) ≤ x k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        push_cast
        linarith [hstep_c k]
    obtain ⟨k, hk⟩ := exists_nat_gt (M' * G0 / 2)
    have hbig : M' < x 0 + (k : ℝ) * (2 / G0) := by
      have h1 : M' < (k : ℝ) * (2 / G0) := by
        have := (div_lt_iff₀ (show (0 : ℝ) < 2 by norm_num)).mp hk
        rw [← mul_div_assoc, lt_div_iff₀ hG0_pos]
        linarith
      linarith [hx1 0]
    linarith [hlin k, hxM' k]
  obtain ⟨K0, hK0⟩ := hx_unbdd (max T0 (Real.exp 1))
  have hx_ge_T0 : ∀ m : ℕ, T0 ≤ x (K0 + m) := fun m =>
    (le_max_left _ _).trans (hK0.trans (hx_mono (Nat.le_add_right K0 m)))
  have hlog_K0_ge1 : 1 ≤ Real.log (x K0) := by
    have h1 : Real.exp 1 ≤ x K0 := (le_max_right _ _).trans hK0
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hlog_exp_step : ∀ m : ℕ, ((7 : ℝ) / 4) * Real.log (x (K0 + m)) ≤ Real.log (x (K0 + m + 1)) := by
    intro m
    set t : ℝ := x (K0 + m)
    have ht_T0 : T0 ≤ t := hx_ge_T0 m
    have ht_pos : 0 < t := hx_pos (K0 + m)
    have hg4 : g (K0 + m) ^ 4 ≤ t := by
      have h1 : g (K0 + m) ^ 4 ≤ ((Real.log t + 2) ^ C) ^ 4 :=
        pow_le_pow_left₀ (hg0 (K0 + m)).le (hg_up (K0 + m)) 4
      exact h1.trans (hT0 t ht_T0)
    have hnext_ge : t ^ 2 / g (K0 + m) ≤ x (K0 + m + 1) := by
      rw [hrec (K0 + m)]
      have : t ^ 2 ≤ t * (t + g (K0 + m) + 1) := by nlinarith [hg0 (K0 + m)]
      exact div_le_div_of_nonneg_right this (hg0 (K0 + m)).le
    have hgp : 0 < g (K0 + m) := hg0 (K0 + m)
    have hpow4 : t ^ 7 ≤ x (K0 + m + 1) ^ 4 := by
      have h1 : (t ^ 2 / g (K0 + m)) ^ 4 ≤ x (K0 + m + 1) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hnext_ge 4
      have h2 : t ^ 7 ≤ (t ^ 2 / g (K0 + m)) ^ 4 := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        have : t ^ 7 * g (K0 + m) ^ 4 ≤ t ^ 7 * t :=
          mul_le_mul_of_nonneg_left hg4 (by positivity)
        linarith [show (t ^ 2) ^ 4 = t ^ 7 * t by ring]
      exact h2.trans h1
    have hlog7 : Real.log (t ^ 7) ≤ Real.log (x (K0 + m + 1) ^ 4) :=
      Real.log_le_log (by positivity) hpow4
    rw [Real.log_pow, Real.log_pow] at hlog7
    push_cast at hlog7
    linarith
  have hlog_growth : ∀ m : ℕ, ((7 : ℝ) / 4) ^ m ≤ Real.log (x (K0 + m)) := by
    intro m
    induction m with
    | zero => simpa using hlog_K0_ge1
    | succ m ih =>
      have hstep := hlog_exp_step m
      have h1 : ((7 : ℝ) / 4) * ((7 : ℝ) / 4) ^ m ≤ ((7 : ℝ) / 4) * Real.log (x (K0 + m)) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      rw [pow_succ, mul_comm]
      exact h1.trans (by simpa [Nat.add_assoc] using hstep)
  -- Choose m large enough so (7/4)^m > C * (K2 + K0 + m + 1) + 1
  obtain ⟨m0, hm0⟩ := exists_nat_gt ((C : ℝ) * (K2 + (K0 : ℝ) + 2) + 1)
  let m : ℕ := max 8 (m0 + 1)
  have hm8 : 8 ≤ m := le_max_left _ _
  let K1' : ℕ := K0 + m
  have hdom : (C : ℝ) * (K2 + (K1' : ℝ) + 1) + 1 ≤ Real.log (x K1') := by
    have hm_gt : (C : ℝ) * (K2 + (K0 : ℝ) + 2) + 1 < (m : ℝ) := by
      have : m0 < m := lt_of_lt_of_le (Nat.lt_succ_self m0) (le_max_right 8 (m0 + 1))
      exact hm0.trans (by exact_mod_cast this)
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hsq_ge : (C : ℝ) * (K2 + (K1' : ℝ) + 1) + 1 ≤ (m : ℝ) ^ 2 := by
      have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
      have hK1'_eq : (K1' : ℝ) = (K0 : ℝ) + (m : ℝ) := by dsimp [K1']; push_cast; rfl
      rw [hK1'_eq]
      have hlin1 : (C : ℝ) * (K2 + ((K0 : ℝ) + (m : ℝ)) + 1) + 1 ≤
          (m : ℝ) * ((C : ℝ) * (K2 + (K0 : ℝ) + 2) + 1) := by
        have hK0_nn : (0 : ℝ) ≤ (K0 : ℝ) := Nat.cast_nonneg K0
        have hstep1 : K2 + ((K0 : ℝ) + (m : ℝ)) + 1 ≤ (m : ℝ) * (K2 + (K0 : ℝ) + 2) := by nlinarith
        have hstep2 := mul_le_mul_of_nonneg_left hstep1 hC0
        linarith [show (m : ℝ) * ((C : ℝ) * (K2 + (K0 : ℝ) + 2) + 1) =
          (C : ℝ) * ((m : ℝ) * (K2 + (K0 : ℝ) + 2)) + (m : ℝ) by ring]
      nlinarith
    exact hsq_ge.trans ((sq_le_seven_quarters_pow hm8).trans (hlog_growth m))
  have ha_lower : ∀ k : ℕ, K1' ≤ k → 1 / (2 : ℝ) ^ K1' ≤ a k := by
    intro k hk
    have htel : a k - a K1' =
        ∑ j ∈ Finset.Ico K1' k, (e j / (2 : ℝ) ^ (j + 1) - Real.log (g j) / (2 : ℝ) ^ (j + 1)) := by
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hsplit : Finset.Ico K1' (k + 1) = insert k (Finset.Ico K1' k) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        linarith [ha_step k]
    have hsum_ge :
        -((C : ℝ) * (K2 + (K1' : ℝ) + 1) / (2 : ℝ) ^ K1') ≤
          ∑ j ∈ Finset.Ico K1' k, (e j / (2 : ℝ) ^ (j + 1) - Real.log (g j) / (2 : ℝ) ^ (j + 1)) := by
      have h1 :
          ∑ j ∈ Finset.Ico K1' k, -((C : ℝ) * (K2 + (j : ℝ)) / (2 : ℝ) ^ (j + 1)) ≤
            ∑ j ∈ Finset.Ico K1' k, (e j / (2 : ℝ) ^ (j + 1) - Real.log (g j) / (2 : ℝ) ^ (j + 1)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hge := div_nonneg (he_nn j) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (j + 1))
        have hle := div_le_div_of_nonneg_right (hlogg_le j) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (j + 1))
        linarith
      have h2 :
          ∑ j ∈ Finset.Ico K1' k, (C : ℝ) * (K2 + (j : ℝ)) / (2 : ℝ) ^ (j + 1) ≤
            (C : ℝ) * (K2 + (K1' : ℝ) + 1) / (2 : ℝ) ^ K1' := by
        have hmul_sum :
            ∑ j ∈ Finset.Ico K1' k, (C : ℝ) * (K2 + (j : ℝ)) / (2 : ℝ) ^ (j + 1) =
              (C : ℝ) * ∑ j ∈ Finset.Ico K1' k, (K2 + (j : ℝ)) / (2 : ℝ) ^ (j + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hmul_sum, linear_tail_sum K2 K1' k hk]
        have hnn : 0 ≤ (K2 + (k : ℝ) + 1) / (2 : ℝ) ^ k :=
          div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
        have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
        have : (C : ℝ) * ((K2 + (K1' : ℝ) + 1) / (2 : ℝ) ^ K1' - (K2 + (k : ℝ) + 1) / (2 : ℝ) ^ k) ≤
            (C : ℝ) * ((K2 + (K1' : ℝ) + 1) / (2 : ℝ) ^ K1') :=
          mul_le_mul_of_nonneg_left (by linarith) hC0
        linarith [show (C : ℝ) * ((K2 + (K1' : ℝ) + 1) / (2 : ℝ) ^ K1') =
          (C : ℝ) * (K2 + (K1' : ℝ) + 1) / (2 : ℝ) ^ K1' by ring]
      rw [Finset.sum_neg_distrib] at h1
      linarith
    have haK1_sub : 1 / (2 : ℝ) ^ K1' ≤ a K1' - (C : ℝ) * (K2 + (K1' : ℝ) + 1) / (2 : ℝ) ^ K1' := by
      dsimp [a]
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hL_ge : 1 / (2 : ℝ) ^ K1' ≤ L :=
    ge_of_tendsto ha_tend (eventually_atTop.mpr ⟨K1', ha_lower⟩)
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
  -- Transfer from log (x k) / 2^k to log (x k + g k) / 2^k
  refine ⟨L, hL_pos, ?_⟩
  let diff : ℕ → ℝ := fun k => Real.log (1 + g k / x k) / (2 : ℝ) ^ k
  have hdiff_tend : Tendsto diff atTop (nhds 0) := by
    refine squeeze_zero (g := fun k => MC * ((1 : ℝ) / 2) ^ k) ?_ ?_ ?_
    · intro k
      dsimp [diff]
      refine div_nonneg (Real.log_nonneg ?_) (by positivity)
      have : 0 < g k / x k := div_pos (hg0 k) (hx_pos k)
      linarith
    · intro k
      dsimp [diff]
      have hpos : 0 < 1 + g k / x k := by
        have : 0 < g k / x k := div_pos (hg0 k) (hx_pos k)
        linarith
      have h1 : Real.log (1 + g k / x k) ≤ g k / x k := by
        linarith [Real.log_le_sub_one_of_pos hpos]
      have h2 : g k / x k ≤ MC := (div_le_iff₀ (hx_pos k)).mpr ((hg_up k).trans (hMC (x k) (hx1 k)))
      have h3 : Real.log (1 + g k / x k) / (2 : ℝ) ^ k ≤ MC * ((1 : ℝ) / 2) ^ k := by
        rw [one_div, inv_pow, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (h1.trans h2) (by positivity)
      exact h3
    · have hpow : Tendsto (fun k => ((1 : ℝ) / 2) ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using hpow.const_mul MC
  have hfun_eq : (fun k : ℕ => Real.log (x k + g k) / (2 : ℝ) ^ k) = fun k => a k + diff k := by
    ext k
    dsimp [a, diff]
    have hmul : x k + g k = x k * (1 + g k / x k) := by
      have hxne : x k ≠ 0 := (hx_pos k).ne'
      field_simp [hxne]
    have hpos : 0 < 1 + g k / x k := by
      have : 0 < g k / x k := div_pos (hg0 k) (hx_pos k)
      linarith
    rw [hmul, Real.log_mul (hx_pos k).ne' hpos.ne', add_div]
  rw [hfun_eq]
  simpa using ha_tend.add hdiff_tend

end OMA.P_oeis_a262228_R1_H2

theorem OMA.solution : OMA.R_oeis_a262228_R1.H2 :=
  OMA.P_oeis_a262228_R1_H2.main_proof
