import OMAStatements.S_oeis_a089494_c2

-- Reduction oeis-a089494-c2.R1 of A089494: finitely many palindromes in every Reverse and Add! trajectory
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a089494_c2_R1

open OMA.S_oeis_a089494_c2

/-! ## Section 1: Decimal Digit and Carry Infrastructure -/

/-- Number of base-10 digits of `n`. -/
private def dlen (n : ℕ) : ℕ := (Nat.digits 10 n).length

/-- The `j`-th base-10 digit of `n` (units digit at `j = 0`). -/
private def dig (n j : ℕ) : ℕ := (n / 10 ^ j) % 10

/-- Predicate asserting that `n` is a base-10 palindrome. -/
private def IsPal (n : ℕ) : Prop := reverseDecimal n = n

/-- Symmetric pair sum of digits of `n` at positions `j` and `dlen n - 1 - j`. -/
private def pairSum (n j : ℕ) : ℕ := dig n j + dig n (dlen n - 1 - j)

/-- Carry entering column `j` in the base-10 addition `n + reverseDecimal n`. -/
private def carry (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => (pairSum n j + carry n j) / 10

lemma dig_lt_ten (n j : ℕ) : dig n j < 10 :=
  Nat.mod_lt _ (by decide)

lemma dlen_eq_log_succ {n : ℕ} (hn : 1 ≤ n) : dlen n = Nat.log 10 n + 1 :=
  Nat.length_digits 10 n (by norm_num) (by omega)

lemma dlen_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ dlen n := by
  rw [dlen_eq_log_succ hn]; omega

lemma pow_dlen_pred_le {n : ℕ} (hn : 1 ≤ n) : 10 ^ (dlen n - 1) ≤ n := by
  rw [dlen_eq_log_succ hn]
  simpa using Nat.pow_log_le_self 10 (by omega : n ≠ 0)

lemma lt_pow_dlen (n : ℕ) : n < 10 ^ dlen n := by
  by_cases hn : n = 0
  · subst hn; simp [dlen]
  · rw [dlen_eq_log_succ (by omega)]
    exact Nat.lt_pow_succ_log_self (by norm_num) n

lemma dlen_eq_of_bounds {n d : ℕ} (hd : 1 ≤ d) (hlo : 10 ^ (d - 1) ≤ n) (hhi : n < 10 ^ d) :
    dlen n = d := by
  have hn : 1 ≤ n := by
    have : 1 ≤ 10 ^ (d - 1) := Nat.one_le_pow _ _ (by decide)
    omega
  rw [dlen_eq_log_succ hn]
  have h1 : d - 1 ≤ Nat.log 10 n := Nat.le_log_of_pow_le (by norm_num) hlo
  have h2 : Nat.log 10 n < d := Nat.log_lt_of_lt_pow (by omega) hhi
  omega

lemma dig_eq_zero_of_dlen_le {n j : ℕ} (h : dlen n ≤ j) : dig n j = 0 := by
  unfold dig
  have hlt : n < 10 ^ j := lt_of_lt_of_le (lt_pow_dlen n) (Nat.pow_le_pow_right (by decide) h)
  rw [Nat.div_eq_of_lt hlt]

lemma dig_top_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ dig n (dlen n - 1) := by
  unfold dig
  have hlo : 10 ^ (dlen n - 1) ≤ n := pow_dlen_pred_le hn
  have hhi : n < 10 ^ dlen n := lt_pow_dlen n
  have hd : 1 ≤ dlen n := dlen_pos hn
  have hpow : 10 ^ dlen n = 10 ^ (dlen n - 1) * 10 := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
  have hq1 : 1 ≤ n / 10 ^ (dlen n - 1) :=
    (Nat.le_div_iff_mul_le (by positivity)).2 (by simpa using hlo)
  have hq2 : n / 10 ^ (dlen n - 1) < 10 :=
    (Nat.div_lt_iff_lt_mul (by positivity)).2 (by omega)
  rw [Nat.mod_eq_of_lt hq2]
  exact hq1

lemma digits_getD_eq_dig (n j : ℕ) : (Nat.digits 10 n).getD j 0 = dig n j := by
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    by_cases hn : n = 0
    · subst hn; simp [dig]
    · rw [Nat.digits_def' (by norm_num) (by omega : 0 < n)]
      cases j with
      | zero => simp [dig]
      | succ j' =>
        simp only [List.getD_cons_succ]
        rw [ih (n / 10) (Nat.div_lt_self (by omega) (by decide)) j']
        simp [dig, Nat.div_div_eq_div_mul, pow_succ']

lemma ofDigits_eq_sum (l : List ℕ) :
    Nat.ofDigits 10 l = ∑ j ∈ Finset.range l.length, l.getD j 0 * 10 ^ j := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [Nat.ofDigits_cons, List.length_cons]
    rw [Finset.sum_range_succ', ih, Finset.mul_sum]
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ']
    ring

lemma eq_sum_dig (n : ℕ) :
    n = ∑ j ∈ Finset.range (dlen n), dig n j * 10 ^ j := by
  conv_lhs => rw [← Nat.ofDigits_digits 10 n]
  rw [ofDigits_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [digits_getD_eq_dig]

lemma eq_sum_dig_of_dlen_le {n M : ℕ} (hM : dlen n ≤ M) :
    n = ∑ j ∈ Finset.range M, dig n j * 10 ^ j := by
  calc n = ∑ j ∈ Finset.range (dlen n), dig n j * 10 ^ j := eq_sum_dig n
    _ = ∑ j ∈ Finset.range M, dig n j * 10 ^ j := by
      apply Finset.sum_subset (Finset.range_mono hM)
      intro j _ hj
      simp only [Finset.mem_range, not_lt] at hj
      rw [dig_eq_zero_of_dlen_le hj, zero_mul]

lemma getD_reverse_eq {l : List ℕ} {j : ℕ} (hj : j < l.length) :
    l.reverse.getD j 0 = l.getD (l.length - 1 - j) 0 := by
  have hj1 : j < l.reverse.length := by simpa using hj
  have hj2 : l.length - 1 - j < l.length := by omega
  rw [List.getD_eq_getElem _ _ hj1, List.getD_eq_getElem _ _ hj2, List.getElem_reverse]

lemma reverseDecimal_eq_sum (n : ℕ) :
    reverseDecimal n = ∑ j ∈ Finset.range (dlen n), dig n (dlen n - 1 - j) * 10 ^ j := by
  unfold reverseDecimal dlen
  rw [ofDigits_eq_sum, List.length_reverse]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hj
  rw [getD_reverse_eq hj, digits_getD_eq_dig]

lemma sum_digits_lt_pow (M : ℕ) (f : ℕ → ℕ) (hf : ∀ j < M, f j < 10) :
    ∑ j ∈ Finset.range M, f j * 10 ^ j < 10 ^ M := by
  induction M generalizing f with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ']
    have h0 : f 0 < 10 := hf 0 (by omega)
    have htail : ∑ j ∈ Finset.range M, f (j + 1) * 10 ^ (j + 1) =
        10 * ∑ j ∈ Finset.range M, f (j + 1) * 10 ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ']
      ring
    rw [htail, pow_zero, mul_one]
    have hih := ih (fun j => f (j + 1)) (fun j hj => hf (j + 1) (by omega))
    rw [pow_succ']
    omega

lemma dig_sum_eq (M : ℕ) (f : ℕ → ℕ) (hf : ∀ j < M, f j < 10) :
    ∀ j < M, dig (∑ i ∈ Finset.range M, f i * 10 ^ i) j = f j := by
  induction M generalizing f with
  | zero => intro j hj; omega
  | succ M ih =>
    intro j hj
    have hsplit : ∑ i ∈ Finset.range (M + 1), f i * 10 ^ i =
        f 0 + 10 * ∑ i ∈ Finset.range M, f (i + 1) * 10 ^ i := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ']
      ring
    rw [hsplit]
    have h0 : f 0 < 10 := hf 0 (by omega)
    cases j with
    | zero =>
      unfold dig
      rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ j' =>
      unfold dig
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv : (f 0 + 10 * ∑ i ∈ Finset.range M, f (i + 1) * 10 ^ i) / 10 =
          ∑ i ∈ Finset.range M, f (i + 1) * 10 ^ i := by
        rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h0, zero_add]
      rw [hdiv]
      exact ih (fun i => f (i + 1)) (fun i hi => hf (i + 1) (by omega)) j' (by omega)

lemma dig_sum_eq_zero_of_ge (M : ℕ) (f : ℕ → ℕ) (hf : ∀ j < M, f j < 10)
    {j : ℕ} (hj : M ≤ j) :
    dig (∑ i ∈ Finset.range M, f i * 10 ^ i) j = 0 := by
  unfold dig
  have hlt : ∑ i ∈ Finset.range M, f i * 10 ^ i < 10 ^ j :=
    lt_of_lt_of_le (sum_digits_lt_pow M f hf) (Nat.pow_le_pow_right (by decide) hj)
  rw [Nat.div_eq_of_lt hlt]

lemma pairSum_le_18 (n j : ℕ) : pairSum n j ≤ 18 := by
  unfold pairSum
  have h1 := dig_lt_ten n j
  have h2 := dig_lt_ten n (dlen n - 1 - j)
  omega

lemma pairSum_symm {n j : ℕ} (hj : j < dlen n) :
    pairSum n (dlen n - 1 - j) = pairSum n j := by
  unfold pairSum
  have heq : dlen n - 1 - (dlen n - 1 - j) = j := by omega
  rw [heq, add_comm]

lemma carry_le_one (n j : ℕ) : carry n j ≤ 1 := by
  induction j with
  | zero => simp [carry]
  | succ j ih =>
    simp only [carry]
    have hps := pairSum_le_18 n j
    omega

lemma sum_pairSum_eq_carry (n m : ℕ) :
    ∑ j ∈ Finset.range m, pairSum n j * 10 ^ j =
      (∑ j ∈ Finset.range m, ((pairSum n j + carry n j) % 10) * 10 ^ j) +
        carry n m * 10 ^ m := by
  induction m with
  | zero => simp [carry]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    set S := ∑ j ∈ Finset.range m, ((pairSum n j + carry n j) % 10) * 10 ^ j
    have hdiv : (pairSum n m + carry n m) % 10 + 10 * carry n (m + 1) =
        pairSum n m + carry n m := by
      simp only [carry]
      exact Nat.mod_add_div (pairSum n m + carry n m) 10
    calc S + carry n m * 10 ^ m + pairSum n m * 10 ^ m
        = S + (pairSum n m + carry n m) * 10 ^ m := by ring
      _ = S + ((pairSum n m + carry n m) % 10 + 10 * carry n (m + 1)) * 10 ^ m := by rw [hdiv]
      _ = S + (pairSum n m + carry n m) % 10 * 10 ^ m + carry n (m + 1) * 10 ^ (m + 1) := by
          rw [pow_succ']; ring

lemma step_eq_sum_pairSum (n : ℕ) :
    step n = ∑ j ∈ Finset.range (dlen n), pairSum n j * 10 ^ j := by
  unfold step pairSum
  calc n + reverseDecimal n
      = (∑ j ∈ Finset.range (dlen n), dig n j * 10 ^ j) +
          (∑ j ∈ Finset.range (dlen n), dig n (dlen n - 1 - j) * 10 ^ j) := by
        rw [← eq_sum_dig n, reverseDecimal_eq_sum n]
    _ = ∑ j ∈ Finset.range (dlen n), (dig n j * 10 ^ j + dig n (dlen n - 1 - j) * 10 ^ j) := by
        rw [← Finset.sum_add_distrib]
    _ = ∑ j ∈ Finset.range (dlen n), (dig n j + dig n (dlen n - 1 - j)) * 10 ^ j := by
        apply Finset.sum_congr rfl; intro j _; ring

lemma step_eq_carry_repr (n : ℕ) :
    step n =
      (∑ j ∈ Finset.range (dlen n), ((pairSum n j + carry n j) % 10) * 10 ^ j) +
        carry n (dlen n) * 10 ^ dlen n := by
  rw [step_eq_sum_pairSum, sum_pairSum_eq_carry]

lemma step_eq_sum_succ (n : ℕ) :
    step n = ∑ j ∈ Finset.range (dlen n + 1),
      (if j < dlen n then (pairSum n j + carry n j) % 10 else carry n (dlen n)) * 10 ^ j := by
  rw [step_eq_carry_repr, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    simp [hj]
  · simp

lemma dig_step_lt {n j : ℕ} (hj : j < dlen n) :
    dig (step n) j = (pairSum n j + carry n j) % 10 := by
  rw [step_eq_sum_succ]
  have hf : ∀ i < dlen n + 1,
      (if i < dlen n then (pairSum n i + carry n i) % 10 else carry n (dlen n)) < 10 := by
    intro i _
    split_ifs
    · exact Nat.mod_lt _ (by decide)
    · have := carry_le_one n (dlen n); omega
  rw [dig_sum_eq (dlen n + 1) _ hf j (by omega)]
  simp [hj]

lemma dig_step_top (n : ℕ) : dig (step n) (dlen n) = carry n (dlen n) := by
  rw [step_eq_sum_succ]
  have hf : ∀ i < dlen n + 1,
      (if i < dlen n then (pairSum n i + carry n i) % 10 else carry n (dlen n)) < 10 := by
    intro i _
    split_ifs
    · exact Nat.mod_lt _ (by decide)
    · have := carry_le_one n (dlen n); omega
  rw [dig_sum_eq (dlen n + 1) _ hf (dlen n) (by omega)]
  simp

lemma dig_step_gt {n j : ℕ} (hj : dlen n < j) : dig (step n) j = 0 := by
  rw [step_eq_sum_succ]
  have hf : ∀ i < dlen n + 1,
      (if i < dlen n then (pairSum n i + carry n i) % 10 else carry n (dlen n)) < 10 := by
    intro i _
    split_ifs
    · exact Nat.mod_lt _ (by decide)
    · have := carry_le_one n (dlen n); omega
  exact dig_sum_eq_zero_of_ge (dlen n + 1) _ hf (by omega)

/-! ## Section 2: Strict Growth, Exponential Growth, Mod 9 & Mod 11 Invariants -/

lemma reverseDecimal_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ reverseDecimal n := by
  rw [reverseDecimal_eq_sum]
  have hd : 1 ≤ dlen n := dlen_pos hn
  have hmem : 0 ∈ Finset.range (dlen n) := Finset.mem_range.2 (by omega)
  have hle := Finset.single_le_sum (f := fun j => dig n (dlen n - 1 - j) * 10 ^ j)
    (fun _ _ => Nat.zero_le _) hmem
  simp only [Nat.sub_zero, pow_zero, mul_one] at hle
  exact le_trans (dig_top_pos hn) hle

lemma lt_step {n : ℕ} (hn : 1 ≤ n) : n < step n := by
  unfold step
  have := reverseDecimal_pos hn
  omega

lemma one_le_step_iter {k : ℕ} (hk : 1 ≤ k) (i : ℕ) : 1 ≤ step^[i] k := by
  induction i with
  | zero => simpa using hk
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := lt_step ih
    omega

lemma step_iter_strictMono {k : ℕ} (hk : 1 ≤ k) : StrictMono (fun i => step^[i] k) := by
  refine strictMono_nat_of_lt_succ (fun i => ?_)
  rw [Function.iterate_succ_apply']
  exact lt_step (one_le_step_iter hk i)

lemma dlen_step_of_carry_zero {n : ℕ} (hn : 1 ≤ n) (hc : carry n (dlen n) = 0) :
    dlen (step n) = dlen n := by
  apply dlen_eq_of_bounds (dlen_pos hn)
  · exact le_trans (pow_dlen_pred_le hn) (le_of_lt (lt_step hn))
  · rw [step_eq_carry_repr, hc, zero_mul, add_zero]
    exact sum_digits_lt_pow (dlen n) _ (fun j _ => Nat.mod_lt _ (by decide))

lemma dlen_step_of_carry_one {n : ℕ} (hc : carry n (dlen n) = 1) :
    dlen (step n) = dlen n + 1 := by
  apply dlen_eq_of_bounds (by omega)
  · rw [step_eq_carry_repr, hc, one_mul]
    simp
  · rw [step_eq_carry_repr, hc, one_mul]
    have hlt := sum_digits_lt_pow (dlen n) (fun j => (pairSum n j + carry n j) % 10)
      (fun j _ => Nat.mod_lt _ (by decide))
    have hpow : 10 ^ (dlen n + 1) = 10 * 10 ^ dlen n := by rw [pow_succ']
    omega

lemma dlen_step_cases {n : ℕ} (hn : 1 ≤ n) :
    dlen (step n) = dlen n ∨ dlen (step n) = dlen n + 1 := by
  have hc := carry_le_one n (dlen n)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with h0 | h1
  · exact Or.inl (dlen_step_of_carry_zero hn h0)
  · exact Or.inr (dlen_step_of_carry_one h1)

lemma dlen_le_dlen_step {n : ℕ} (hn : 1 ≤ n) : dlen n ≤ dlen (step n) := by
  rcases dlen_step_cases hn with h | h <;> omega

lemma dlen_step_iter_mono {k : ℕ} (hk : 1 ≤ k) {i j : ℕ} (hij : i ≤ j) :
    dlen (step^[i] k) ≤ dlen (step^[j] k) := by
  induction hij with
  | refl => exact le_refl _
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans ih (dlen_le_dlen_step (one_le_step_iter hk _))

lemma ten_mul_step_ge_of_dig_zero_pos {n : ℕ} (hn : 1 ≤ n) (h0 : 1 ≤ dig n 0) :
    11 * n ≤ 10 * step n := by
  have hd : 1 ≤ dlen n := dlen_pos hn
  have hrev : 10 ^ (dlen n - 1) ≤ reverseDecimal n := by
    rw [reverseDecimal_eq_sum]
    have hmem : dlen n - 1 ∈ Finset.range (dlen n) := Finset.mem_range.2 (by omega)
    have hle := Finset.single_le_sum (f := fun j => dig n (dlen n - 1 - j) * 10 ^ j)
      (fun _ _ => Nat.zero_le _) hmem
    have hsub : dlen n - 1 - (dlen n - 1) = 0 := Nat.sub_self _
    rw [hsub] at hle
    calc 10 ^ (dlen n - 1) = 1 * 10 ^ (dlen n - 1) := by ring
      _ ≤ dig n 0 * 10 ^ (dlen n - 1) := Nat.mul_le_mul_right _ h0
      _ ≤ _ := hle
  have hlt : n < 10 ^ dlen n := lt_pow_dlen n
  have hpow : 10 ^ dlen n = 10 * 10 ^ (dlen n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  unfold step
  omega

/-- Unconditional exponential growth: every two Reverse-and-Add steps multiply `n` by at least `11/10`. -/
theorem exponential_growth_two_steps {n : ℕ} (hn : 1 ≤ n) :
    11 * n ≤ 10 * step^[2] n := by
  rw [Function.iterate_succ_apply', Function.iterate_one]
  by_cases h0 : 1 ≤ dig n 0
  · have h1 := ten_mul_step_ge_of_dig_zero_pos hn h0
    have h2 : step n ≤ step (step n) := le_of_lt (lt_step (by have := lt_step hn; omega))
    omega
  · have hz : dig n 0 = 0 := by omega
    have hstep0 : 1 ≤ dig (step n) 0 := by
      rw [dig_step_lt (dlen_pos hn)]
      simp only [carry, pairSum, Nat.sub_zero, hz, zero_add, add_zero]
      have htop1 := dig_top_pos hn
      have htop2 := dig_lt_ten n (dlen n - 1)
      rw [Nat.mod_eq_of_lt htop2]
      exact htop1
    have hsn : 1 ≤ step n := by have := lt_step hn; omega
    have h1 := ten_mul_step_ge_of_dig_zero_pos hsn hstep0
    have h2 : n ≤ step n := le_of_lt (lt_step hn)
    omega

lemma dlen_tendsto {k : ℕ} (hk : 1 ≤ k) (L : ℕ) :
    ∃ N : ℕ, ∀ i ≥ N, L ≤ dlen (step^[i] k) := by
  have hge : ∀ m, k + m ≤ step^[m] k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have := lt_step (one_le_step_iter hk m)
      omega
  refine ⟨10 ^ L, fun i hi => ?_⟩
  have h1 := hge i
  have hlt : step^[i] k < 10 ^ dlen (step^[i] k) := lt_pow_dlen _
  have hpow : 10 ^ L < 10 ^ dlen (step^[i] k) := by omega
  have hL : L < dlen (step^[i] k) :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).1 hpow
  omega

/-- Every number is congruent to its digit reversal modulo 9. -/
theorem reverseDecimal_modEq_nine (n : ℕ) : reverseDecimal n ≡ n [MOD 9] := by
  have hpow : ∀ j, 10 ^ j ≡ 1 [MOD 9] := fun j => by
    have : 10 ≡ 1 [MOD 9] := by decide
    simpa using this.pow j
  have hsum : ∀ (M : ℕ) (f : ℕ → ℕ),
      (∑ j ∈ Finset.range M, f j * 10 ^ j) ≡ (∑ j ∈ Finset.range M, f j) [MOD 9] := by
    intro M f
    induction M with
    | zero => rfl
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact ih.add (by simpa using (Nat.ModEq.refl (f M)).mul (hpow M))
  rw [reverseDecimal_eq_sum]
  conv_rhs => rw [eq_sum_dig n]
  refine (hsum (dlen n) _).trans ?_
  symm
  refine (hsum (dlen n) _).trans ?_
  have hrev : ∑ j ∈ Finset.range (dlen n), dig n (dlen n - 1 - j) =
      ∑ j ∈ Finset.range (dlen n), dig n j := by
    simpa using Finset.sum_range_reflect (fun j => dig n j) (dlen n)
  rw [hrev]

/-- Trajectory modulo 9: `step^[i] k ≡ 2^i * k [MOD 9]`. -/
theorem step_iter_modEq_nine (k i : ℕ) : step^[i] k ≡ 2 ^ i * k [MOD 9] := by
  induction i with
  | zero => simp [Nat.ModEq.refl]
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have h1 : step (step^[i] k) ≡ 2 * step^[i] k [MOD 9] := by
      change step^[i] k + reverseDecimal (step^[i] k) ≡ 2 * step^[i] k [MOD 9]
      have h2 := (Nat.ModEq.refl (step^[i] k)).add (reverseDecimal_modEq_nine (step^[i] k))
      simpa [two_mul] using h2
    refine h1.trans ?_
    have h3 := (Nat.ModEq.refl 2).mul ih
    simpa [pow_succ', mul_assoc] using h3

/-- Characterization of palindromes by digit symmetry. -/
theorem isPal_iff_dig_symm (n : ℕ) :
    IsPal n ↔ ∀ j < dlen n, dig n j = dig n (dlen n - 1 - j) := by
  unfold IsPal
  constructor
  · intro hpal j hj
    have hdig : dig (reverseDecimal n) j = dig n (dlen n - 1 - j) := by
      rw [reverseDecimal_eq_sum]
      exact dig_sum_eq (dlen n) _ (fun i _ => dig_lt_ten n _) j hj
    rw [← hdig, hpal]
  · intro hsym
    rw [reverseDecimal_eq_sum]
    conv_rhs => rw [eq_sum_dig n]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    rw [hsym j hj]

/-- No positive multiple of 10 is a palindrome. -/
theorem not_isPal_of_ten_dvd {n : ℕ} (hn : 1 ≤ n) (hdvd : 10 ∣ n) : ¬ IsPal n := by
  intro hpal
  have h0 := (isPal_iff_dig_symm n).1 hpal 0 (dlen_pos hn)
  simp only [Nat.sub_zero] at h0
  have hz : dig n 0 = 0 := by
    unfold dig
    simpa using Nat.mod_eq_zero_of_dvd hdvd
  have htop := dig_top_pos hn
  omega

/-- Every even-digit-length number has `11 ∣ step n`. -/
theorem eleven_dvd_step_of_even_dlen {n : ℕ} (heven : Even (dlen n)) : 11 ∣ step n := by
  rw [← Int.natCast_dvd_natCast]
  have hmod : ((step n : ℕ) : ℤ) ≡ 0 [ZMOD 11] := by
    rw [step_eq_sum_pairSum]
    push_cast
    have hpow : ∀ j : ℕ, ((10 : ℤ) ^ j) ≡ (-1 : ℤ) ^ j [ZMOD 11] := fun j => by
      have : (10 : ℤ) ≡ -1 [ZMOD 11] := by decide
      exact this.pow j
    have hsum : ∀ (M : ℕ) (f : ℕ → ℤ),
        (∑ j ∈ Finset.range M, f j * (10 : ℤ) ^ j) ≡
          (∑ j ∈ Finset.range M, f j * (-1 : ℤ) ^ j) [ZMOD 11] := by
      intro M f
      induction M with
      | zero => rfl
      | succ M ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        exact ih.add ((Int.ModEq.refl (f M)).mul (hpow M))
    refine (hsum (dlen n) (fun j => (pairSum n j : ℤ))).trans ?_
    have hzero : ∑ j ∈ Finset.range (dlen n), (pairSum n j : ℤ) * (-1 : ℤ) ^ j = 0 := by
      rcases heven with ⟨m, hm⟩
      have hreflect :
          ∑ j ∈ Finset.range (dlen n), (pairSum n j : ℤ) * (-1 : ℤ) ^ j =
            ∑ j ∈ Finset.range (dlen n),
              (pairSum n (dlen n - 1 - j) : ℤ) * (-1 : ℤ) ^ (dlen n - 1 - j) := by
        simpa using (Finset.sum_range_reflect
          (fun j => (pairSum n j : ℤ) * (-1 : ℤ) ^ j) (dlen n)).symm
      have hneg :
          ∑ j ∈ Finset.range (dlen n),
              (pairSum n (dlen n - 1 - j) : ℤ) * (-1 : ℤ) ^ (dlen n - 1 - j) =
            - ∑ j ∈ Finset.range (dlen n), (pairSum n j : ℤ) * (-1 : ℤ) ^ j := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        simp only [Finset.mem_range] at hj
        rw [pairSum_symm hj]
        have hpar : (-1 : ℤ) ^ (dlen n - 1 - j) = -((-1 : ℤ) ^ j) := by
          have hodd : Odd (dlen n - 1) := by
            rcases m with _ | m'
            · omega
            · refine ⟨m', by omega⟩
          have : (-1 : ℤ) ^ (dlen n - 1 - j) * (-1 : ℤ) ^ j = -1 := by
            rw [← pow_add, Nat.sub_add_cancel (by omega : j ≤ dlen n - 1)]
            exact hodd.neg_one_pow
          have hsq : (-1 : ℤ) ^ j * (-1 : ℤ) ^ j = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          calc (-1 : ℤ) ^ (dlen n - 1 - j)
              = (-1 : ℤ) ^ (dlen n - 1 - j) * ((-1 : ℤ) ^ j * (-1 : ℤ) ^ j) := by rw [hsq, mul_one]
            _ = ((-1 : ℤ) ^ (dlen n - 1 - j) * (-1 : ℤ) ^ j) * (-1 : ℤ) ^ j := by ring
            _ = -((-1 : ℤ) ^ j) := by rw [this]; ring
        rw [hpar]
        ring
      linarith
    rw [hzero]
  exact Int.dvd_of_emod_eq_zero (by simpa [Int.ModEq] using hmod)

/-- Every even-digit-length palindrome is divisible by 11. -/
theorem eleven_dvd_of_isPal_even_dlen {n : ℕ} (hpal : IsPal n) (heven : Even (dlen n)) :
    11 ∣ n := by
  have hdvd : 11 ∣ step n := eleven_dvd_step_of_even_dlen heven
  have hstep : step n = 2 * n := by
    unfold step
    rw [hpal]
    ring
  rw [hstep] at hdvd
  exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 11 2) hdvd)

/-! ## Section 3: Complete Single-Step Palindrome Dichotomy & Sharp Max-Run-4 Theorem -/

/-- Carry-free palindrome dichotomy: `step n` is a same-length palindrome iff all digit pair sums are `≤ 9`. -/
theorem isPal_step_no_overflow_iff {n : ℕ} (hn : 1 ≤ n) :
    (IsPal (step n) ∧ carry n (dlen n) = 0) ↔ ∀ j < dlen n, pairSum n j ≤ 9 := by
  set d := dlen n with hd_def
  constructor
  · rintro ⟨hpal, hc_top⟩
    have hd_step : dlen (step n) = d := dlen_step_of_carry_zero hn hc_top
    have hsym := (isPal_iff_dig_symm (step n)).1 hpal
    rw [hd_step] at hsym
    have hcarry_symm : ∀ j < d, carry n j = carry n (d - 1 - j) := by
      intro j hj
      have hj' : d - 1 - j < d := by omega
      have h1 := hsym j hj
      rw [dig_step_lt hj, dig_step_lt hj', pairSum_symm hj] at h1
      have hc1 := carry_le_one n j
      have hc2 := carry_le_one n (d - 1 - j)
      omega
    have hcarry_shift : ∀ j < d, carry n (j + 1) = carry n (d - j) := by
      intro j hj
      have hsub : d - 1 - j + 1 = d - j := by omega
      have hc : carry n (d - 1 - j + 1) = (pairSum n (d - 1 - j) + carry n (d - 1 - j)) / 10 := rfl
      rw [hsub, pairSum_symm hj, ← hcarry_symm j hj] at hc
      exact hc.symm
    have hcarry_zero : ∀ m ≤ d, carry n m = 0 ∧ carry n (d - m) = 0 := by
      intro m
      induction m with
      | zero =>
        intro _; exact ⟨rfl, by simpa using hc_top⟩
      | succ m ih =>
        intro hm
        have ⟨hcm, hcdm⟩ := ih (by omega)
        constructor
        · rw [hcarry_shift m (by omega), hcdm]
        · have hsub : d - (m + 1) = d - 1 - m := by omega
          rw [hsub, ← hcarry_symm m (by omega), hcm]
    intro j hj
    have hc1 : carry n j = 0 := (hcarry_zero j (by omega)).1
    have hc2 : carry n (j + 1) = 0 := (hcarry_zero (j + 1) (by omega)).1
    simp only [carry, hc1, add_zero] at hc2
    omega
  · intro hle
    have hcz : ∀ j ≤ d, carry n j = 0 := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        simp only [carry, ih (by omega), add_zero]
        have := hle j (by omega)
        omega
    have hc_top : carry n d = 0 := hcz d (le_refl d)
    refine ⟨?_, hc_top⟩
    have hd_step : dlen (step n) = d := dlen_step_of_carry_zero hn hc_top
    rw [isPal_iff_dig_symm (step n), hd_step]
    intro j hj
    have hj' : d - 1 - j < d := by omega
    rw [dig_step_lt hj, dig_step_lt hj', hcz j (by omega), hcz (d - 1 - j) (by omega),
      pairSum_symm hj]

/-- Overflow palindrome dichotomy: `step n` is a `(dlen n + 1)`-digit palindrome iff
    `pairSum n 0 = 11` and every `pairSum n j ∈ {0, 11}`. -/
theorem isPal_step_overflow_iff {n : ℕ} (hn : 1 ≤ n) :
    (IsPal (step n) ∧ carry n (dlen n) = 1) ↔
      pairSum n 0 = 11 ∧ ∀ j < dlen n, pairSum n j = 0 ∨ pairSum n j = 11 := by
  set d := dlen n with hd_def
  have hd_pos : 1 ≤ d := dlen_pos hn
  constructor
  · rintro ⟨hpal, hc_top⟩
    have hd_step : dlen (step n) = d + 1 := dlen_step_of_carry_one hc_top
    have hsym := (isPal_iff_dig_symm (step n)).1 hpal
    rw [hd_step] at hsym
    have hs0 : pairSum n 0 = 11 := by
      have h0 := hsym 0 (by omega)
      simp only [Nat.add_sub_cancel, Nat.sub_zero] at h0
      rw [dig_step_lt (by omega : 0 < d), dig_step_top, hc_top] at h0
      simp only [carry, add_zero] at h0
      have hps0 := pairSum_le_18 n 0
      have h1_or_11 : pairSum n 0 = 1 ∨ pairSum n 0 = 11 := by omega
      rcases h1_or_11 with h1 | h11
      · exfalso
        have htop_ps : pairSum n (d - 1) = 1 := by
          have := pairSum_symm (n := n) (j := 0) (by omega)
          simpa using this.trans h1
        have hct : carry n d = (pairSum n (d - 1) + carry n (d - 1)) / 10 := by
          conv_lhs => rw [← Nat.sub_add_cancel hd_pos]
          rfl
        have hcm := carry_le_one n (d - 1)
        omega
      · exact h11
    refine ⟨hs0, ?_⟩
    intro j hj
    induction j with
    | zero => exact Or.inr hs0
    | succ j ih =>
      have hj_prev : pairSum n j = 0 ∨ pairSum n j = 11 := ih (by omega)
      have hc_succ : carry n (j + 1) = if pairSum n j = 11 then 1 else 0 := by
        simp only [carry]
        have hcj := carry_le_one n j
        rcases hj_prev with h0 | h11
        · rw [h0]; simp; omega
        · rw [h11]; simp; omega
      have hpos : d + 1 - 1 - (j + 1) = d - 1 - j := by omega
      have heq := hsym (j + 1) (by omega)
      rw [hpos, dig_step_lt (by omega : j + 1 < d), dig_step_lt (by omega : d - 1 - j < d),
        pairSum_symm (by omega : j < d)] at heq
      have hcj1 := carry_le_one n (j + 1)
      have hcdj := carry_le_one n (d - 1 - j)
      have hrhs : (pairSum n j + carry n (d - 1 - j)) % 10 =
          carry n (j + 1) + carry n (d - 1 - j) := by
        rcases hj_prev with h0 | h11
        · rw [hc_succ, if_neg (by omega), h0]; omega
        · rw [hc_succ, if_pos h11, h11]; omega
      rw [hrhs] at heq
      have hdiv_lhs : (pairSum n (j + 1) + carry n (j + 1)) % 10 + 10 * carry n (j + 2) =
          pairSum n (j + 1) + carry n (j + 1) :=
        Nat.mod_add_div (pairSum n (j + 1) + carry n (j + 1)) 10
      have hcdj_def : carry n (d - 1 - j) =
          (pairSum n (j + 1) + carry n (d - 2 - j)) / 10 := by
        have hsub : d - 1 - j = (d - 2 - j) + 1 := by omega
        have hsym2 : pairSum n (d - 2 - j) = pairSum n (j + 1) := by
          have := pairSum_symm (n := n) (j := j + 1) (by omega)
          have hidx : d - 1 - (j + 1) = d - 2 - j := by omega
          rwa [hidx] at this
        conv_lhs => rw [hsub]
        simp only [carry, hsym2]
      have hc_lo := carry_le_one n (j + 2)
      have hc_prev2 := carry_le_one n (d - 2 - j)
      have hs_eq : pairSum n (j + 1) = 10 * carry n (j + 2) + carry n (d - 1 - j) := by omega
      rw [hs_eq] at hcdj_def
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc_lo with hf0 | hf1
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcdj with hg0 | hg1
        · left; omega
        · exfalso; rw [hf0, hg1] at hcdj_def; omega
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcdj with hg0 | hg1
        · exfalso; rw [hf1, hg0] at hcdj_def; omega
        · right; omega
  · rintro ⟨hs0, hall⟩
    have hc_char : ∀ j < d, carry n (j + 1) = if pairSum n j = 11 then 1 else 0 := by
      intro j hj
      simp only [carry]
      have hcj := carry_le_one n j
      rcases hall j hj with h0 | h11
      · rw [h0]; simp; omega
      · rw [h11]; simp; omega
    have hc_top : carry n d = 1 := by
      have h1 := hc_char (d - 1) (by omega)
      have hsub : d - 1 + 1 = d := Nat.sub_add_cancel hd_pos
      rw [hsub] at h1
      have hps : pairSum n (d - 1) = 11 := by
        have := pairSum_symm (n := n) (j := 0) (by omega)
        simpa using this.trans hs0
      rw [h1, if_pos hps]
    refine ⟨?_, hc_top⟩
    have hd_step : dlen (step n) = d + 1 := dlen_step_of_carry_one hc_top
    rw [isPal_iff_dig_symm (step n), hd_step]
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      simp only [Nat.add_sub_cancel, Nat.sub_zero]
      rw [dig_step_lt (by omega : 0 < d), dig_step_top, hc_top]
      simp [carry, hs0]
    · by_cases hjd : j = d
      · subst hjd
        simp only [Nat.add_sub_cancel, Nat.sub_self]
        rw [dig_step_top, dig_step_lt (by omega : 0 < d), hc_top]
        simp [carry, hs0]
      · have hjlt : j < d := by omega
        have hpos : d + 1 - 1 - j = d - j := by omega
        rw [hpos, dig_step_lt hjlt, dig_step_lt (by omega : d - j < d)]
        have h1 : (pairSum n j + carry n j) % 10 =
            carry n (j + 1) + carry n j := by
          rw [hc_char j hjlt]
          have hcj := carry_le_one n j
          rcases hall j hjlt with h0 | h11
          · rw [h0]; simp; omega
          · rw [h11]; simp; omega
        have h2 : (pairSum n (d - j) + carry n (d - j)) % 10 =
            carry n (d - j + 1) + carry n (d - j) := by
          rw [hc_char (d - j) (by omega)]
          have hcdj := carry_le_one n (d - j)
          rcases hall (d - j) (by omega) with h0 | h11
          · rw [h0]; simp; omega
          · rw [h11]; simp; omega
        rw [h1, h2]
        have hcA : carry n (d - j) = carry n (j + 1) := by
          have hsub : d - j = (d - 1 - j) + 1 := by omega
          rw [hsub, hc_char (d - 1 - j) (by omega), hc_char j hjlt, pairSum_symm hjlt]
        have hcB : carry n (d - j + 1) = carry n j := by
          have hsub : j = (j - 1) + 1 := by omega
          have hsym2 : pairSum n (d - j) = pairSum n (j - 1) := by
            have := pairSum_symm (n := n) (j := j - 1) (by omega)
            have hidx : d - 1 - (j - 1) = d - j := by omega
            rwa [hidx] at this
          rw [hc_char (d - j) (by omega), hsym2]
          conv_rhs => rw [hsub]
          rw [hc_char (j - 1) (by omega)]
        rw [hcA, hcB, add_comm]

/-- In an overflow palindrome hit with odd input length `2m + 1`, the central digit must be `0`. -/
theorem overflow_odd_mid_zero {n m : ℕ} (hn : 1 ≤ n) (hlen : dlen n = 2 * m + 1)
    (hpal : IsPal (step n)) (hov : carry n (dlen n) = 1) : dig n m = 0 := by
  have ⟨_, hall⟩ := (isPal_step_overflow_iff hn).1 ⟨hpal, hov⟩
  have hm := hall m (by omega)
  have hps : pairSum n m = 2 * dig n m := by
    unfold pairSum
    have hidx : dlen n - 1 - m = m := by omega
    rw [hidx]; ring
  omega

/-- Every digit of an overflow palindrome `step n` is in `{0, 1, 2}`. -/
theorem overflow_digits_le_two {n : ℕ} (hn : 1 ≤ n)
    (hpal : IsPal (step n)) (hov : carry n (dlen n) = 1) :
    ∀ j < dlen (step n), dig (step n) j ≤ 2 := by
  have ⟨_, hall⟩ := (isPal_step_overflow_iff hn).1 ⟨hpal, hov⟩
  rw [dlen_step_of_carry_one hov]
  intro j hj
  by_cases hjd : j = dlen n
  · subst hjd; rw [dig_step_top, hov]; decide
  · rw [dig_step_lt (by omega)]
    have hcj := carry_le_one n j
    rcases hall j (by omega) with h0 | h11 <;> omega

/-- Consecutive palindrome characterization: for a palindrome `P ≥ 1`, `step P` is a palindrome
    iff every digit of `P` is `≤ 4` (in particular, `step P` can never be an overflow palindrome). -/
theorem isPal_step_of_isPal_iff {n : ℕ} (hn : 1 ≤ n) (hpal : IsPal n) :
    IsPal (step n) ↔ ∀ j < dlen n, dig n j ≤ 4 := by
  have hsym := (isPal_iff_dig_symm n).1 hpal
  have hps : ∀ j < dlen n, pairSum n j = 2 * dig n j := by
    intro j hj
    unfold pairSum
    rw [← hsym j hj]
    ring
  constructor
  · intro hstep_pal
    have hno_ov : carry n (dlen n) = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (carry_le_one n (dlen n)) with h0 | h1
      · exact h0
      · exfalso
        have ⟨hs0, _⟩ := (isPal_step_overflow_iff hn).1 ⟨hstep_pal, h1⟩
        have := hps 0 (dlen_pos hn)
        omega
    have hle := (isPal_step_no_overflow_iff hn).1 ⟨hstep_pal, hno_ov⟩
    intro j hj
    have := hle j hj
    have := hps j hj
    omega
  · intro hle4
    have hle9 : ∀ j < dlen n, pairSum n j ≤ 9 := by
      intro j hj
      rw [hps j hj]
      have := hle4 j hj
      omega
    exact ((isPal_step_no_overflow_iff hn).2 hle9).1

lemma dig_step_of_isPal_le_four {n : ℕ} (hn : 1 ≤ n) (hpal : IsPal n)
    (hle4 : ∀ j < dlen n, dig n j ≤ 4) :
    dlen (step n) = dlen n ∧ ∀ j < dlen n, dig (step n) j = 2 * dig n j := by
  have hsym := (isPal_iff_dig_symm n).1 hpal
  have hps : ∀ j < dlen n, pairSum n j = 2 * dig n j := by
    intro j hj; unfold pairSum; rw [← hsym j hj]; ring
  have hle9 : ∀ j < dlen n, pairSum n j ≤ 9 := fun j hj => by
    rw [hps j hj]; have := hle4 j hj; omega
  have hcz : ∀ j ≤ dlen n, carry n j = 0 := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      simp only [carry, ih (by omega), add_zero]
      have := hle9 j (by omega)
      omega
  refine ⟨dlen_step_of_carry_zero hn (hcz _ (le_refl _)), fun j hj => ?_⟩
  rw [dig_step_lt hj, hcz j (by omega), add_zero, hps j hj]
  have := hle4 j hj
  omega

/-- Every overflow palindrome hit automatically produces at least three consecutive palindromes. -/
theorem overflow_forces_triple_pal {n : ℕ} (hn : 1 ≤ n)
    (hpal : IsPal (step n)) (hov : carry n (dlen n) = 1) :
    IsPal (step^[2] n) ∧ IsPal (step^[3] n) := by
  have h1 : 1 ≤ step n := by have := lt_step hn; omega
  have hdig1 := overflow_digits_le_two hn hpal hov
  have hpal2 : IsPal (step (step n)) :=
    (isPal_step_of_isPal_iff h1 hpal).2 (fun j hj => by have := hdig1 j hj; omega)
  have ⟨hd2, hdig2⟩ := dig_step_of_isPal_le_four h1 hpal (fun j hj => by have := hdig1 j hj; omega)
  have h2 : 1 ≤ step (step n) := by have := lt_step h1; omega
  have hpal3 : IsPal (step (step (step n))) :=
    (isPal_step_of_isPal_iff h2 hpal2).2 (fun j hj => by
      rw [hd2] at hj
      rw [hdig2 j hj]
      have := hdig1 j hj
      omega)
  exact ⟨by simpa [Function.iterate_succ_apply'] using hpal2,
    by simpa [Function.iterate_succ_apply'] using hpal3⟩

/-- Sharp Max-Run-4 Theorem: no Reverse-and-Add trajectory contains five consecutive palindromes. -/
theorem no_five_consecutive_pals {n : ℕ} (hn : 1 ≤ n) :
    ¬ (IsPal n ∧ IsPal (step n) ∧ IsPal (step^[2] n) ∧ IsPal (step^[3] n) ∧ IsPal (step^[4] n)) := by
  rintro ⟨p0, p1, p2, p3, p4⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at p2 p3 p4
  have h1 : 1 ≤ step n := by have := lt_step hn; omega
  have h2 : 1 ≤ step (step n) := by have := lt_step h1; omega
  have h3 : 1 ≤ step (step (step n)) := by have := lt_step h2; omega
  have le0 := (isPal_step_of_isPal_iff hn p0).1 p1
  have ⟨d1, dg1⟩ := dig_step_of_isPal_le_four hn p0 le0
  have le1 := (isPal_step_of_isPal_iff h1 p1).1 p2
  have ⟨d2, dg2⟩ := dig_step_of_isPal_le_four h1 p1 le1
  have le2 := (isPal_step_of_isPal_iff h2 p2).1 p3
  have ⟨d3, dg3⟩ := dig_step_of_isPal_le_four h2 p2 le2
  have le3 := (isPal_step_of_isPal_iff h3 p3).1 p4
  set j := dlen n - 1
  have hj : j < dlen n := by have := dlen_pos hn; omega
  have htop : 1 ≤ dig n j := dig_top_pos hn
  have h4 := le3 j (by omega)
  rw [dg3 j (by omega), dg2 j (by omega), dg1 j hj] at h4
  omega

/-! ## Section 4: Outer-3-Digit Carry Automaton & Rank-14 DAG Certificate (Gap ≤ 3 Exclusion) -/

/-- Exact outer-2-digit carry transition over-approximation (sound for all `n` with `4 ≤ dlen n`). -/
private def stepOuter2 (u0 u1 m0 m1 : ℕ) (cin : Bool) : (ℕ × ℕ) × (ℕ × ℕ) × Bool :=
  let v0 := u0 + m0
  let nu0 := v0 % 10
  let c1 := v0 / 10
  let nu1 := (u1 + m1 + c1) % 10
  let ci := if cin then 1 else 0
  let w1 := m1 + u1 + ci
  let nm1 := w1 % 10
  let d1 := w1 / 10
  let w0 := m0 + u0 + d1
  let nm0 := w0 % 10
  let ov := w0 / 10
  if ov == 0 then
    ((nu0, nu1), (nm0, nm1), (!cin) && decide (u0 + m0 ≤ 9) && decide (u1 + m1 ≤ 9))
  else
    ((nu0, nu1), (1, nm0),
      decide (u0 + m0 = 11) && (decide (u1 + m1 = 0) || decide (u1 + m1 = 11)) &&
      decide (nu0 = 1) && decide (nu1 = nm0))

/-- Exact outer-3-digit carry transition over-approximation (sound for all `n` with `6 ≤ dlen n`). -/
private def stepOuter3 (u0 u1 u2 m0 m1 m2 : ℕ) (cin : Bool) : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × Bool :=
  let v0 := u0 + m0
  let nu0 := v0 % 10
  let c1 := v0 / 10
  let v1 := u1 + m1 + c1
  let nu1 := v1 % 10
  let c2 := v1 / 10
  let nu2 := (u2 + m2 + c2) % 10
  let ci := if cin then 1 else 0
  let w2 := m2 + u2 + ci
  let nm2 := w2 % 10
  let d1 := w2 / 10
  let w1 := m1 + u1 + d1
  let nm1 := w1 % 10
  let d2 := w1 / 10
  let w0 := m0 + u0 + d2
  let nm0 := w0 % 10
  let ov := w0 / 10
  if ov == 0 then
    ((nu0, nu1, nu2), (nm0, nm1, nm2),
      (!cin) && decide (u0 + m0 ≤ 9) && decide (u1 + m1 ≤ 9) && decide (u2 + m2 ≤ 9))
  else
    ((nu0, nu1, nu2), (1, nm0, nm1),
      decide (u0 + m0 = 11) &&
      (decide (u1 + m1 = 0) || decide (u1 + m1 = 11)) &&
      (decide (u2 + m2 = 0) || decide (u2 + m2 = 11)) &&
      decide (nu0 = 1) && decide (nu1 = nm0) && decide (nu2 = nm1))

/-- Topological DAG rank on the 90 outer-2-digit palindrome states `(a0, a1)` (`1 ≤ a0 ≤ 9`, `0 ≤ a1 ≤ 9`). -/
private def rank2 : ℕ → ℕ → ℕ
  | 1, a1 => [8, 3, 2, 2, 1, 5, 4, 11, 0, 0].getD a1 0
  | 2, a1 => [7, 6, 2, 1, 1, 2, 1, 1, 0, 0].getD a1 0
  | 3, a1 => [9, 4, 13, 3, 8, 2, 1, 2, 2, 0].getD a1 0
  | 4, a1 => [6, 1, 5, 1, 1, 1, 0, 1, 0, 0].getD a1 0
  | 5, a1 => [4, 3, 6, 12, 1, 3, 2, 5, 1, 10].getD a1 0
  | 6, a1 => [4, 3, 3, 1, 12, 9, 2, 3, 7, 4].getD a1 0
  | 7, a1 => [4, 6, 11, 0, 0, 3, 2, 4, 0, 0].getD a1 0
  | 8, a1 => [5, 1, 0, 0, 0, 1, 0, 0, 0, 0].getD a1 0
  | 9, a1 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD a1 0
  | _, _ => 0

/-- Full DAG rank on outer-3-digit palindrome states `(a0, a1, a2)`, bounded by `14`. -/
private def fullRank (a0 a1 a2 : ℕ) : ℕ :=
  if a0 = 3 ∧ a1 = 2 ∧ a2 = 7 then 14 else rank2 a0 a1

/-- Check that every gap-≤-3 outer-2-digit transition strictly decreases `rank2`,
    except possibly the unique self-loop `(3, 2) → (3, 2)`. -/
private def checkRank2Step (a0 a1 : ℕ) (c1 c2 c3 : Bool) : Bool :=
  let r1 := stepOuter2 a0 a1 a0 a1 c1
  let ok1 := !r1.2.2 || decide (rank2 r1.1.1 r1.1.2 < rank2 a0 a1) ||
    (decide (a0 = 3 ∧ a1 = 2 ∧ r1.1.1 = 3 ∧ r1.1.2 = 2))
  let r2 := stepOuter2 r1.1.1 r1.1.2 r1.2.1.1 r1.2.1.2 c2
  let ok2 := !r2.2.2 || decide (rank2 r2.1.1 r2.1.2 < rank2 a0 a1) ||
    (decide (a0 = 3 ∧ a1 = 2 ∧ r2.1.1 = 3 ∧ r2.1.2 = 2))
  let r3 := stepOuter2 r2.1.1 r2.1.2 r2.2.1.1 r2.2.1.2 c3
  let ok3 := !r3.2.2 || decide (rank2 r3.1.1 r3.1.2 < rank2 a0 a1) ||
    (decide (a0 = 3 ∧ a1 = 2 ∧ r3.1.1 = 3 ∧ r3.1.2 = 2))
  ok1 && ok2 && ok3

/-- Check that the unique `(3, 2) → (3, 2)` outer-2-digit loop strictly breaks at the 3rd digit:
    from `(3, 2, a2)`, reaching `(3, 2, b2)` in `1..3` steps forces `a2 = 7` and `b2 = 9`. -/
private def checkState32 (a2 : ℕ) (c1 c2 c3 : Bool) : Bool :=
  let r1 := stepOuter3 3 2 a2 3 2 a2 c1
  let ok1 := !r1.2.2 || !(decide (r1.1.1 = 3 ∧ r1.1.2.1 = 2)) || decide (a2 = 7 ∧ r1.1.2.2 = 9)
  let r2 := stepOuter3 r1.1.1 r1.1.2.1 r1.1.2.2 r1.2.1.1 r1.2.1.2.1 r1.2.1.2.2 c2
  let ok2 := !r2.2.2 || !(decide (r2.1.1 = 3 ∧ r2.1.2.1 = 2)) || decide (a2 = 7 ∧ r2.1.2.2 = 9)
  let r3 := stepOuter3 r2.1.1 r2.1.2.1 r2.1.2.2 r2.2.1.1 r2.2.1.2.1 r2.2.1.2.2 c3
  let ok3 := !r3.2.2 || !(decide (r3.1.1 = 3 ∧ r3.1.2.1 = 2)) || decide (a2 = 7 ∧ r3.1.2.2 = 9)
  ok1 && ok2 && ok3

lemma checkRank2_all :
    ∀ a0 : Fin 9, ∀ a1 : Fin 10, ∀ c1 c2 c3 : Bool,
      checkRank2Step (a0.val + 1) a1.val c1 c2 c3 = true := by
  decide

lemma checkState32_all :
    ∀ a2 : Fin 10, ∀ c1 c2 c3 : Bool,
      checkState32 a2.val c1 c2 c3 = true := by
  decide

/-- Soundness of `stepOuter2` for all `x` with `4 ≤ dlen x`. -/
lemma stepOuter2_sound {x : ℕ} (hx : 4 ≤ dlen x) :
    (stepOuter2 (dig x 0) (dig x 1) (dig x (dlen x - 1)) (dig x (dlen x - 2))
      (decide (carry x (dlen x - 2) = 1))).1 = (dig (step x) 0, dig (step x) 1) ∧
    (stepOuter2 (dig x 0) (dig x 1) (dig x (dlen x - 1)) (dig x (dlen x - 2))
      (decide (carry x (dlen x - 2) = 1))).2.1 =
        (dig (step x) (dlen (step x) - 1), dig (step x) (dlen (step x) - 2)) ∧
    (IsPal (step x) →
      (stepOuter2 (dig x 0) (dig x 1) (dig x (dlen x - 1)) (dig x (dlen x - 2))
        (decide (carry x (dlen x - 2) = 1))).2.2 = true) := by
  set d := dlen x
  set cin := decide (carry x (d - 2) = 1)
  have hxpos : 1 ≤ x := by
    by_contra h
    have hz : x = 0 := by omega
    subst hz; simp [d, dlen] at hx
  have hcin_val : (if cin then 1 else 0) = carry x (d - 2) := by
    have := carry_le_one x (d - 2)
    split_ifs with h
    · simp only [cin, decide_eq_true_eq] at h; omega
    · simp only [cin, decide_eq_true_eq] at h; omega
  have hps0 : dig x 0 + dig x (d - 1) = pairSum x 0 := by
    unfold pairSum; simp [d]
  have hps1 : dig x 1 + dig x (d - 2) = pairSum x 1 := by
    unfold pairSum; congr 2
  have hps_d2 : dig x (d - 2) + dig x 1 = pairSum x (d - 2) := by
    have := pairSum_symm (n := x) (j := 1) (by omega)
    have hidx : d - 1 - 1 = d - 2 := by omega
    rw [hidx] at this
    rw [this]; unfold pairSum; rw [hidx, add_comm]
  have hps_d1 : dig x (d - 1) + dig x 0 = pairSum x (d - 1) := by
    have := pairSum_symm (n := x) (j := 0) (by omega)
    simp only [Nat.sub_zero] at this
    rw [this]; unfold pairSum; simp [d, add_comm]
  have hc1 : (dig x 0 + dig x (d - 1)) / 10 = carry x 1 := by
    simp only [carry, add_zero, hps0]
  have hcd1 : (dig x (d - 2) + dig x 1 + carry x (d - 2)) / 10 = carry x (d - 1) := by
    have hsub : d - 1 = (d - 2) + 1 := by omega
    conv_rhs => rw [hsub]
    simp only [carry, hps_d2]
  have hcd : (dig x (d - 1) + dig x 0 + carry x (d - 1)) / 10 = carry x d := by
    have hsub : d = (d - 1) + 1 := by omega
    conv_rhs => rw [hsub]
    simp only [carry, hps_d1]
  have hnu0 : (dig x 0 + dig x (d - 1)) % 10 = dig (step x) 0 := by
    rw [dig_step_lt (by omega : 0 < d)]; simp [carry, hps0]
  have hnu1 : (dig x 1 + dig x (d - 2) + carry x 1) % 10 = dig (step x) 1 := by
    rw [dig_step_lt (by omega : 1 < d), hps1]
  have hnm1 : (dig x (d - 2) + dig x 1 + carry x (d - 2)) % 10 = dig (step x) (d - 2) := by
    rw [dig_step_lt (by omega : d - 2 < d), hps_d2]
  have hnm0 : (dig x (d - 1) + dig x 0 + carry x (d - 1)) % 10 = dig (step x) (d - 1) := by
    rw [dig_step_lt (by omega : d - 1 < d), hps_d1]
  change (stepOuter2 (dig x 0) (dig x 1) (dig x (d - 1)) (dig x (d - 2)) cin).1 = _ ∧
    (stepOuter2 (dig x 0) (dig x 1) (dig x (d - 1)) (dig x (d - 2)) cin).2.1 = _ ∧
    (IsPal (step x) → (stepOuter2 (dig x 0) (dig x 1) (dig x (d - 1)) (dig x (d - 2)) cin).2.2 = true)
  dsimp only [stepOuter2]
  rw [hcin_val, hc1, hcd1, hcd, hnu0, hnu1, hnm1, hnm0]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (carry_le_one x d) with h0 | h1
  · have hd'_eq : dlen (step x) = d := dlen_step_of_carry_zero hxpos h0
    simp only [h0, beq_self_eq_true, ↓reduceIte, hd'_eq, true_and]
    intro hpal
    have hle := (isPal_step_no_overflow_iff hxpos).1 ⟨hpal, h0⟩
    have hcz : ∀ j ≤ d, carry x j = 0 := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        simp only [carry, ih (by omega), add_zero]
        have := hle j (by omega)
        omega
    have hcin_f : cin = false := by
      simp [cin, hcz (d - 2) (by omega)]
    have h0le : dig x 0 + dig x (d - 1) ≤ 9 := by rw [hps0]; exact hle 0 (by omega)
    have h1le : dig x 1 + dig x (d - 2) ≤ 9 := by rw [hps1]; exact hle 1 (by omega)
    simp [hcin_f, h0le, h1le]
  · have hd'_eq : dlen (step x) = d + 1 := dlen_step_of_carry_one h1
    have htop1 : dig (step x) d = 1 := by rw [dig_step_top, h1]
    have hsub1 : dlen (step x) - 1 = d := by omega
    have hsub2 : dlen (step x) - 2 = d - 1 := by omega
    simp only [h1, show ((1 : ℕ) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
      hsub1, hsub2, htop1, true_and]
    intro hpal
    have ⟨hs0, hall⟩ := (isPal_step_overflow_iff hxpos).1 ⟨hpal, h1⟩
    have hsym := (isPal_iff_dig_symm (step x)).1 hpal
    have hd0 : dig (step x) 0 = 1 := by
      have htmp := hsym 0 (by omega)
      rw [show dlen (step x) - 1 - 0 = d by omega, htop1] at htmp
      exact htmp
    have hd1 : dig (step x) 1 = dig (step x) (d - 1) := by
      have htmp := hsym 1 (by omega)
      rw [show dlen (step x) - 1 - 1 = d - 1 by omega] at htmp
      exact htmp
    have hs1 := hall 1 (by omega)
    rw [hps0, hps1]
    simp [hs0, hs1, hd0, hd1]

/-- Soundness of `stepOuter3` for all `x` with `6 ≤ dlen x`. -/
lemma stepOuter3_sound {x : ℕ} (hx : 6 ≤ dlen x) :
    (stepOuter3 (dig x 0) (dig x 1) (dig x 2)
      (dig x (dlen x - 1)) (dig x (dlen x - 2)) (dig x (dlen x - 3))
      (decide (carry x (dlen x - 3) = 1))).1 = (dig (step x) 0, dig (step x) 1, dig (step x) 2) ∧
    (stepOuter3 (dig x 0) (dig x 1) (dig x 2)
      (dig x (dlen x - 1)) (dig x (dlen x - 2)) (dig x (dlen x - 3))
      (decide (carry x (dlen x - 3) = 1))).2.1 =
        (dig (step x) (dlen (step x) - 1), dig (step x) (dlen (step x) - 2),
          dig (step x) (dlen (step x) - 3)) ∧
    (IsPal (step x) →
      (stepOuter3 (dig x 0) (dig x 1) (dig x 2)
        (dig x (dlen x - 1)) (dig x (dlen x - 2)) (dig x (dlen x - 3))
        (decide (carry x (dlen x - 3) = 1))).2.2 = true) := by
  set d := dlen x
  set cin := decide (carry x (d - 3) = 1)
  have hxpos : 1 ≤ x := by
    by_contra h
    have hz : x = 0 := by omega
    subst hz; simp [d, dlen] at hx
  have hcin_val : (if cin then 1 else 0) = carry x (d - 3) := by
    have := carry_le_one x (d - 3)
    split_ifs with h
    · simp only [cin, decide_eq_true_eq] at h; omega
    · simp only [cin, decide_eq_true_eq] at h; omega
  have hps0 : dig x 0 + dig x (d - 1) = pairSum x 0 := by unfold pairSum; simp [d]
  have hps1 : dig x 1 + dig x (d - 2) = pairSum x 1 := by unfold pairSum; congr 2
  have hps2 : dig x 2 + dig x (d - 3) = pairSum x 2 := by unfold pairSum; congr 2
  have hps_d3 : dig x (d - 3) + dig x 2 = pairSum x (d - 3) := by
    have := pairSum_symm (n := x) (j := 2) (by omega)
    have hidx : d - 1 - 2 = d - 3 := by omega
    rw [hidx] at this; rw [this]; unfold pairSum; rw [hidx, add_comm]
  have hps_d2 : dig x (d - 2) + dig x 1 = pairSum x (d - 2) := by
    have := pairSum_symm (n := x) (j := 1) (by omega)
    have hidx : d - 1 - 1 = d - 2 := by omega
    rw [hidx] at this; rw [this]; unfold pairSum; rw [hidx, add_comm]
  have hps_d1 : dig x (d - 1) + dig x 0 = pairSum x (d - 1) := by
    have := pairSum_symm (n := x) (j := 0) (by omega)
    simp only [Nat.sub_zero] at this
    rw [this]; unfold pairSum; simp [d, add_comm]
  have hc1 : (dig x 0 + dig x (d - 1)) / 10 = carry x 1 := by simp only [carry, add_zero, hps0]
  have hc2 : (dig x 1 + dig x (d - 2) + carry x 1) / 10 = carry x 2 := by
    simp only [carry, hps1]
  have hcd2 : (dig x (d - 3) + dig x 2 + carry x (d - 3)) / 10 = carry x (d - 2) := by
    have hsub : d - 2 = (d - 3) + 1 := by omega
    conv_rhs => rw [hsub]
    simp only [carry, hps_d3]
  have hcd1 : (dig x (d - 2) + dig x 1 + carry x (d - 2)) / 10 = carry x (d - 1) := by
    have hsub : d - 1 = (d - 2) + 1 := by omega
    conv_rhs => rw [hsub]
    simp only [carry, hps_d2]
  have hcd : (dig x (d - 1) + dig x 0 + carry x (d - 1)) / 10 = carry x d := by
    have hsub : d = (d - 1) + 1 := by omega
    conv_rhs => rw [hsub]
    simp only [carry, hps_d1]
  have hnu0 : (dig x 0 + dig x (d - 1)) % 10 = dig (step x) 0 := by
    rw [dig_step_lt (by omega : 0 < d)]; simp [carry, hps0]
  have hnu1 : (dig x 1 + dig x (d - 2) + carry x 1) % 10 = dig (step x) 1 := by
    rw [dig_step_lt (by omega : 1 < d), hps1]
  have hnu2 : (dig x 2 + dig x (d - 3) + carry x 2) % 10 = dig (step x) 2 := by
    rw [dig_step_lt (by omega : 2 < d), hps2]
  have hnm2 : (dig x (d - 3) + dig x 2 + carry x (d - 3)) % 10 = dig (step x) (d - 3) := by
    rw [dig_step_lt (by omega : d - 3 < d), hps_d3]
  have hnm1 : (dig x (d - 2) + dig x 1 + carry x (d - 2)) % 10 = dig (step x) (d - 2) := by
    rw [dig_step_lt (by omega : d - 2 < d), hps_d2]
  have hnm0 : (dig x (d - 1) + dig x 0 + carry x (d - 1)) % 10 = dig (step x) (d - 1) := by
    rw [dig_step_lt (by omega : d - 1 < d), hps_d1]
  change (stepOuter3 (dig x 0) (dig x 1) (dig x 2)
      (dig x (d - 1)) (dig x (d - 2)) (dig x (d - 3)) cin).1 = _ ∧
    (stepOuter3 (dig x 0) (dig x 1) (dig x 2)
      (dig x (d - 1)) (dig x (d - 2)) (dig x (d - 3)) cin).2.1 = _ ∧
    (IsPal (step x) → (stepOuter3 (dig x 0) (dig x 1) (dig x 2)
      (dig x (d - 1)) (dig x (d - 2)) (dig x (d - 3)) cin).2.2 = true)
  dsimp only [stepOuter3]
  rw [hcin_val, hc1, hc2, hcd2, hcd1, hcd, hnu0, hnu1, hnu2, hnm2, hnm1, hnm0]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (carry_le_one x d) with h0 | h1
  · have hd'_eq : dlen (step x) = d := dlen_step_of_carry_zero hxpos h0
    simp only [h0, beq_self_eq_true, ↓reduceIte, hd'_eq, true_and]
    intro hpal
    have hle := (isPal_step_no_overflow_iff hxpos).1 ⟨hpal, h0⟩
    have hcz : ∀ j ≤ d, carry x j = 0 := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        simp only [carry, ih (by omega), add_zero]
        have := hle j (by omega)
        omega
    have hcin_f : cin = false := by simp [cin, hcz (d - 3) (by omega)]
    have h0le : dig x 0 + dig x (d - 1) ≤ 9 := by rw [hps0]; exact hle 0 (by omega)
    have h1le : dig x 1 + dig x (d - 2) ≤ 9 := by rw [hps1]; exact hle 1 (by omega)
    have h2le : dig x 2 + dig x (d - 3) ≤ 9 := by rw [hps2]; exact hle 2 (by omega)
    simp [hcin_f, h0le, h1le, h2le]
  · have hd'_eq : dlen (step x) = d + 1 := dlen_step_of_carry_one h1
    have htop1 : dig (step x) d = 1 := by rw [dig_step_top, h1]
    have hsub1 : dlen (step x) - 1 = d := by omega
    have hsub2 : dlen (step x) - 2 = d - 1 := by omega
    have hsub3 : dlen (step x) - 3 = d - 2 := by omega
    simp only [h1, show ((1 : ℕ) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
      hsub1, hsub2, hsub3, htop1, true_and]
    intro hpal
    have ⟨hs0, hall⟩ := (isPal_step_overflow_iff hxpos).1 ⟨hpal, h1⟩
    have hsym := (isPal_iff_dig_symm (step x)).1 hpal
    have hd0 : dig (step x) 0 = 1 := by
      have htmp := hsym 0 (by omega)
      rw [show dlen (step x) - 1 - 0 = d by omega, htop1] at htmp
      exact htmp
    have hd1 : dig (step x) 1 = dig (step x) (d - 1) := by
      have htmp := hsym 1 (by omega)
      rw [show dlen (step x) - 1 - 1 = d - 1 by omega] at htmp
      exact htmp
    have hd2 : dig (step x) 2 = dig (step x) (d - 2) := by
      have htmp := hsym 2 (by omega)
      rw [show dlen (step x) - 1 - 2 = d - 2 by omega] at htmp
      exact htmp
    have hs1 := hall 1 (by omega)
    have hs2 := hall 2 (by omega)
    rw [hps0, hps1, hps2]
    simp [hs0, hs1, hs2, hd0, hd1, hd2]

/-- Every gap-≤-3 palindrome transition with `6 ≤ dlen P` strictly decreases `fullRank` (which is `≤ 14`). -/
theorem gap_le_three_rank_decreases {P : ℕ} (hP_len : 6 ≤ dlen P) (hP : IsPal P)
    {g : ℕ} (hg1 : 1 ≤ g) (hg3 : g ≤ 3) (hR : IsPal (step^[g] P)) :
    fullRank (dig (step^[g] P) 0) (dig (step^[g] P) 1) (dig (step^[g] P) 2) <
      fullRank (dig P 0) (dig P 1) (dig P 2) := by
  have hP_pos : 1 ≤ P := by
    by_contra h; have hz : P = 0 := by omega
    subst hz; simp [dlen] at hP_len
  have hP_sym := (isPal_iff_dig_symm P).1 hP
  have ha0_eq : dig P (dlen P - 1) = dig P 0 := (hP_sym 0 (by omega)).symm
  have ha1_eq : dig P (dlen P - 2) = dig P 1 := by
    have := hP_sym 1 (by omega)
    have hidx : dlen P - 1 - 1 = dlen P - 2 := by omega
    rw [hidx] at this; exact this.symm
  have ha2_eq : dig P (dlen P - 3) = dig P 2 := by
    have := hP_sym 2 (by omega)
    have hidx : dlen P - 1 - 2 = dlen P - 3 := by omega
    rw [hidx] at this; exact this.symm
  have ha0_pos : 1 ≤ dig P 0 := by rw [← ha0_eq]; exact dig_top_pos hP_pos
  have ha0_lt : dig P 0 < 10 := dig_lt_ten P 0
  have ha1_lt : dig P 1 < 10 := dig_lt_ten P 1
  have ha2_lt : dig P 2 < 10 := dig_lt_ten P 2
  set x1 := step P
  set x2 := step x1
  set x3 := step x2
  have hx1_len : 6 ≤ dlen x1 := le_trans hP_len (dlen_le_dlen_step hP_pos)
  have hx1_pos : 1 ≤ x1 := by have := lt_step hP_pos; omega
  have hx2_len : 6 ≤ dlen x2 := le_trans hx1_len (dlen_le_dlen_step hx1_pos)
  set c1 := decide (carry P (dlen P - 2) = 1)
  set c2 := decide (carry x1 (dlen x1 - 2) = 1)
  set c3 := decide (carry x2 (dlen x2 - 2) = 1)
  have s1 := stepOuter2_sound (x := P) (by omega)
  have s2 := stepOuter2_sound (x := x1) (by omega)
  have s3 := stepOuter2_sound (x := x2) (by omega)
  rw [ha0_eq, ha1_eq] at s1
  have hchk2 := checkRank2_all ⟨dig P 0 - 1, by omega⟩ ⟨dig P 1, ha1_lt⟩ c1 c2 c3
  have ha0_sub : (dig P 0 - 1) + 1 = dig P 0 := by omega
  rw [ha0_sub] at hchk2
  have hrank2_or :
      rank2 (dig (step^[g] P) 0) (dig (step^[g] P) 1) < rank2 (dig P 0) (dig P 1) ∨
        (dig P 0 = 3 ∧ dig P 1 = 2 ∧
          dig (step^[g] P) 0 = 3 ∧ dig (step^[g] P) 1 = 2) := by
    dsimp only [checkRank2Step] at hchk2
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk2
    rcases hchk2 with ⟨⟨hok1, hok2⟩, hok3⟩
    have hg_cases : g = 1 ∨ g = 2 ∨ g = 3 := by omega
    rcases hg_cases with rfl | rfl | rfl
    · have hp1 : (stepOuter2 (dig P 0) (dig P 1) (dig P 0) (dig P 1) c1).2.2 = true :=
        s1.2.2 (by simpa [x1] using hR)
      rcases hok1 with (hfalse | hlt) | hexc
      · rw [hp1] at hfalse; cases hfalse
      · left; rw [s1.1] at hlt; simpa [x1] using hlt
      · right; rw [s1.1] at hexc; simpa [x1] using hexc
    · have hR2 : IsPal x2 := by simpa [x2, x1, Function.iterate_succ_apply'] using hR
      rw [s1.1, s1.2.1] at hok2
      have hp2 := s2.2.2 hR2
      rcases hok2 with (hfalse | hlt) | hexc
      · rw [hp2] at hfalse; cases hfalse
      · left; rw [s2.1] at hlt; simpa [x2, x1, Function.iterate_succ_apply'] using hlt
      · right; rw [s2.1] at hexc; simpa [x2, x1, Function.iterate_succ_apply'] using hexc
    · have hR3 : IsPal x3 := by simpa [x3, x2, x1, Function.iterate_succ_apply'] using hR
      rw [s1.1, s1.2.1] at hok3
      rw [s2.1, s2.2.1] at hok3
      have hp3 := s3.2.2 hR3
      rcases hok3 with (hfalse | hlt) | hexc
      · rw [hp3] at hfalse; cases hfalse
      · left; rw [s3.1] at hlt; simpa [x3, x2, x1, Function.iterate_succ_apply'] using hlt
      · right; rw [s3.1] at hexc; simpa [x3, x2, x1, Function.iterate_succ_apply'] using hexc
  rcases hrank2_or with hlt | ⟨hP0, hP1, hR0, hR1⟩
  · have hmax : ∀ a0 < 10, ∀ a1 < 10, rank2 a0 a1 ≤ 13 := by
      have : ∀ a0 : Fin 10, ∀ a1 : Fin 10, rank2 a0.val a1.val ≤ 13 := by decide
      intro a0 ha0 a1 ha1; exact this ⟨a0, ha0⟩ ⟨a1, ha1⟩
    have hnot32 : ¬ (dig (step^[g] P) 0 = 3 ∧ dig (step^[g] P) 1 = 2) := by
      rintro ⟨h0, h1⟩
      rw [h0, h1] at hlt
      have : rank2 3 2 = 13 := by decide
      have hm := hmax (dig P 0) ha0_lt (dig P 1) ha1_lt
      omega
    unfold fullRank
    rw [if_neg (by tauto)]
    split_ifs with hsrc
    · have : rank2 (dig P 0) (dig P 1) = 13 := by rw [hsrc.1, hsrc.2.1]; decide
      omega
    · exact hlt
  · set d1 := decide (carry P (dlen P - 3) = 1)
    set d2 := decide (carry x1 (dlen x1 - 3) = 1)
    set d3 := decide (carry x2 (dlen x2 - 3) = 1)
    have t1 := stepOuter3_sound (x := P) hP_len
    have t2 := stepOuter3_sound (x := x1) hx1_len
    have t3 := stepOuter3_sound (x := x2) hx2_len
    rw [ha0_eq, ha1_eq, ha2_eq, hP0, hP1] at t1
    have hchk3 := checkState32_all ⟨dig P 2, ha2_lt⟩ d1 d2 d3
    dsimp only [checkState32] at hchk3
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at hchk3
    rcases hchk3 with ⟨⟨hok1, hok2⟩, hok3⟩
    have h79 : dig P 2 = 7 ∧ dig (step^[g] P) 2 = 9 := by
      have hg_cases : g = 1 ∨ g = 2 ∨ g = 3 := by omega
      rcases hg_cases with rfl | rfl | rfl
      · have hp1 := t1.2.2 (by simpa [x1] using hR)
        rcases hok1 with (hfalse | hne) | hres
        · rw [hp1] at hfalse; cases hfalse
        · exfalso; rw [t1.1] at hne; exact hne (by simpa [x1] using And.intro hR0 hR1)
        · rw [t1.1] at hres; simpa [x1] using hres
      · have hR2 : IsPal x2 := by simpa [x2, x1, Function.iterate_succ_apply'] using hR
        rw [t1.1, t1.2.1] at hok2
        have hp2 := t2.2.2 hR2
        rcases hok2 with (hfalse | hne) | hres
        · rw [hp2] at hfalse; cases hfalse
        · exfalso; rw [t2.1] at hne; exact hne (by simpa [x2, x1, Function.iterate_succ_apply'] using And.intro hR0 hR1)
        · rw [t2.1] at hres; simpa [x2, x1, Function.iterate_succ_apply'] using hres
      · have hR3 : IsPal x3 := by simpa [x3, x2, x1, Function.iterate_succ_apply'] using hR
        rw [t1.1, t1.2.1] at hok3
        rw [t2.1, t2.2.1] at hok3
        have hp3 := t3.2.2 hR3
        rcases hok3 with (hfalse | hne) | hres
        · rw [hp3] at hfalse; cases hfalse
        · exfalso; rw [t3.1] at hne; exact hne (by simpa [x3, x2, x1, Function.iterate_succ_apply'] using And.intro hR0 hR1)
        · rw [t3.1] at hres; simpa [x3, x2, x1, Function.iterate_succ_apply'] using hres
    unfold fullRank
    rw [hP0, hP1, hR0, hR1, h79.1, h79.2]
    decide

/-- No Reverse-and-Add trajectory can contain an infinite sequence of palindromes with `6 ≤ dlen`
    and all consecutive gaps `≤ 3` (in fact at most 15 such palindromes can occur in a row). -/
theorem no_infinite_gap_le_three_pals {k : ℕ} (p : ℕ → ℕ)
    (hlen : ∀ r, 6 ≤ dlen (step^[p r] k))
    (hpal : ∀ r, IsPal (step^[p r] k))
    (hinc : ∀ r, p r < p (r + 1))
    (hgap : ∀ r, p (r + 1) ≤ p r + 3) : False := by
  let f : ℕ → ℕ := fun r =>
    fullRank (dig (step^[p r] k) 0) (dig (step^[p r] k) 1) (dig (step^[p r] k) 2)
  have hdec : ∀ r, f (r + 1) < f r := by
    intro r
    set g := p (r + 1) - p r
    have hg1 : 1 ≤ g := by have := hinc r; omega
    have hg3 : g ≤ 3 := by have := hgap r; omega
    have heq : step^[p (r + 1)] k = step^[g] (step^[p r] k) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt (hinc r))]
    dsimp only [f]
    rw [heq]
    exact gap_le_three_rank_decreases (hlen r) (hpal r) hg1 hg3 (heq ▸ hpal (r + 1))
  have hbound : ∀ r, f r + r ≤ f 0 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have h1 := hdec r
      omega
  have := hbound (f 0 + 1)
  omega

/-! ## Section 5: Reduction Hypotheses and Main Theorem -/

/-- Hypothesis 1 (Overflow-Resonance Finiteness):
    Every Reverse-and-Add trajectory has only finitely many `{0, 11}` overflow-resonance entries
    (with `≥ 6` digits), i.e., inputs whose single-step output is a longer palindrome. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    {i : ℕ |
      let x := step^[i] k
      let d := (Nat.digits 10 x).length
      6 ≤ d ∧
      x % 10 + (x / 10 ^ (d - 1)) % 10 = 11 ∧
      ∀ j < d,
        (x / 10 ^ j) % 10 + (x / 10 ^ (d - 1 - j)) % 10 = 0 ∨
        (x / 10 ^ j) % 10 + (x / 10 ^ (d - 1 - j)) % 10 = 11}.Finite

/-- Hypothesis 2 (Carry-Free Gap-≥-4 Return Finiteness):
    Every Reverse-and-Add trajectory has only finitely many carry-free non-palindromic returns
    (all digit pair sums `≤ 9`, with `≥ 6` digits) immediately following a run of at least three
    consecutive non-palindromes. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    {i : ℕ |
      let x := step^[i + 2] k
      let d := (Nat.digits 10 x).length
      6 ≤ d ∧
      reverseDecimal (step^[i] k) ≠ step^[i] k ∧
      reverseDecimal (step^[i + 1] k) ≠ step^[i + 1] k ∧
      reverseDecimal x ≠ x ∧
      ∀ j < d,
        (x / 10 ^ j) % 10 + (x / 10 ^ (d - 1 - j)) % 10 ≤ 9}.Finite

/-- Main reduction of `oeis-a089494-c2`: `H1` and `H2` together imply finiteness of palindromes
    in every Reverse-and-Add trajectory, via the unconditional single-step dichotomy and the
    outer-3-digit rank-14 DAG exclusion of infinite gap-≤-3 palindrome chains. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a089494_c2.main := by
  intro hH1 hH2 k hk
  by_contra hinf
  have hinf' : {i : ℕ | IsPal (step^[i] k)}.Infinite := hinf
  obtain ⟨N0, hN0⟩ := dlen_tendsto hk 6
  obtain ⟨M1, hM1⟩ := (hH1 k hk).bddAbove
  obtain ⟨M2, hM2⟩ := (hH2 k hk).bddAbove
  set N := max N0 (max (M1 + 1) (M2 + 1))
  have hex_above : ∀ m : ℕ, ∃ q, m < q ∧ IsPal (step^[q] k) := by
    intro m
    by_contra hnone
    push Not at hnone
    have hsub : {i : ℕ | IsPal (step^[i] k)} ⊆ Set.Iic m := by
      intro i hi
      by_contra hgt
      exact hnone i (by simpa using hgt) hi
    exact hinf' ((Set.finite_Iic m).subset hsub)
  classical
  let nextPal (m : ℕ) : ℕ := Nat.find (hex_above m)
  have hnext_spec : ∀ m, m < nextPal m ∧ IsPal (step^[nextPal m] k) :=
    fun m => Nat.find_spec (hex_above m)
  have hnext_min : ∀ m j, m < j → j < nextPal m → ¬ IsPal (step^[j] k) := by
    intro m j hmj hjlt hpalj
    exact Nat.find_min (hex_above m) hjlt ⟨hmj, hpalj⟩
  have hgap_le_three : ∀ m ≥ N, nextPal m ≤ m + 3 := by
    intro m hm
    by_contra hbig
    set q := nextPal m
    set i := q - 3
    have hnp0 : ¬ IsPal (step^[i] k) := hnext_min m i (by omega) (by omega)
    have hnp1 : ¬ IsPal (step^[i + 1] k) := hnext_min m (i + 1) (by omega) (by omega)
    have hnp2 : ¬ IsPal (step^[i + 2] k) := hnext_min m (i + 2) (by omega) (by omega)
    have hstep_q : step (step^[i + 2] k) = step^[q] k := by
      rw [← Function.iterate_succ_apply' step (i + 2) k]
      congr 1; omega
    have hpal_step : IsPal (step (step^[i + 2] k)) := by
      rw [hstep_q]; exact (hnext_spec m).2
    have hx_pos : 1 ≤ step^[i + 2] k := one_le_step_iter hk (i + 2)
    have hx_len : 6 ≤ dlen (step^[i + 2] k) := hN0 (i + 2) (by omega)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (carry_le_one (step^[i + 2] k) (dlen (step^[i + 2] k))) with h0 | h1
    · have hle9 := (isPal_step_no_overflow_iff hx_pos).1 ⟨hpal_step, h0⟩
      have hmem2 : i ∈ {i : ℕ |
          let x := step^[i + 2] k
          let d := (Nat.digits 10 x).length
          6 ≤ d ∧
          reverseDecimal (step^[i] k) ≠ step^[i] k ∧
          reverseDecimal (step^[i + 1] k) ≠ step^[i + 1] k ∧
          reverseDecimal x ≠ x ∧
          ∀ j < d,
            (x / 10 ^ j) % 10 + (x / 10 ^ (d - 1 - j)) % 10 ≤ 9} :=
        ⟨hx_len, hnp0, hnp1, hnp2, hle9⟩
      have hi_le : i ≤ M2 := hM2 hmem2
      omega
    · have ⟨hs0, hall⟩ := (isPal_step_overflow_iff hx_pos).1 ⟨hpal_step, h1⟩
      have hmem1 : (i + 2) ∈ {i : ℕ |
          let x := step^[i] k
          let d := (Nat.digits 10 x).length
          6 ≤ d ∧
          x % 10 + (x / 10 ^ (d - 1)) % 10 = 11 ∧
          ∀ j < d,
            (x / 10 ^ j) % 10 + (x / 10 ^ (d - 1 - j)) % 10 = 0 ∨
            (x / 10 ^ j) % 10 + (x / 10 ^ (d - 1 - j)) % 10 = 11} := by
        refine ⟨hx_len, ?_, hall⟩
        simpa [pairSum, dig, dlen] using hs0
      have hi_le : i + 2 ≤ M1 := hM1 hmem1
      omega
  let p : ℕ → ℕ := Nat.rec (nextPal N) (fun _ prev => nextPal prev)
  have hp_ge : ∀ r, N ≤ p r := by
    intro r
    induction r with
    | zero => exact le_of_lt (hnext_spec N).1
    | succ r ih => exact le_trans ih (le_of_lt (hnext_spec (p r)).1)
  have hp_len : ∀ r, 6 ≤ dlen (step^[p r] k) := fun r =>
    hN0 (p r) (le_trans (le_max_left _ _) (hp_ge r))
  have hp_pal : ∀ r, IsPal (step^[p r] k) := by
    intro r
    cases r with
    | zero => exact (hnext_spec N).2
    | succ r => exact (hnext_spec (p r)).2
  have hp_inc : ∀ r, p r < p (r + 1) := fun r => (hnext_spec (p r)).1
  have hp_gap : ∀ r, p (r + 1) ≤ p r + 3 := fun r => hgap_le_three (p r) (hp_ge r)
  exact no_infinite_gap_le_three_pals p hp_len hp_pal hp_inc hp_gap

end OMA.R_oeis_a089494_c2_R1
