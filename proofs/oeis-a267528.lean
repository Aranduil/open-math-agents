import OMAStatements.S_oeis_a267528

open OMA.S_oeis_a267528
open PowerSeries Finset

private def live : ℕ → ℤ → Prop
  | 0, i => i = 0
  | 1, i => i < -1 ∨ i = 0 ∨ 2 ≤ i
  | m + 2, i =>
    let n : ℤ := (m : ℤ) + 2
    i < -n ∨ 2 ≤ i ∨ (-n + 2 ≤ i ∧ i % 2 = 0)

private lemma rule141_table (l c r : Bool) :
    ruleOut l c r = true ↔
      ((¬l = true) ∧ (c = true ∨ (¬r = true))) ∨ (l = true ∧ c = true ∧ r = true) := by
  cases l <;> cases c <;> cases r <;> decide

private lemma cell_iff_live (n : ℕ) (i : ℤ) : cell n i = true ↔ live n i := by
  induction n generalizing i with
  | zero => simp [cell, live]
  | succ n ih =>
    rw [cell, rule141_table, ih, ih, ih]
    match n with
    | 0 => dsimp [live]; omega
    | 1 => change _ ↔ live (0 + 2) i; dsimp [live]; omega
    | m + 2 => change _ ↔ live ((m + 1) + 2) i; dsimp [live]; omega


-- In a prefix of length j, count the alternating part up to the
-- origin, then the solid tail beginning two places to its right.
private theorem count (n : ℕ) (hn : 2 ≤ n) : a n = ↑(n+n/2-1) := by
  let f (j : ℕ) : ℤ := ↑((min j (n+1) - 1 - n%2)/2 + (j-(n+2)))
  obtain ⟨k,e⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  have d (j : ℕ) : (if cell n ((j:ℤ)-n) then (1:ℤ) else 0) = f (j+1) - f j := by
    subst n
    simp only [cell_iff_live,live,f]
    split_ifs <;> omega
  simp only [a,d,sum_range_sub]
  dsimp [f]
  omega

private abbrev p (k : ℕ) := k%3=0 ∨ k%3=2

theorem OMA.solution : type_of% @OMA.S_oeis_a267528.main := by
  have recn (n : ℕ) (h : 4 < n) : a n = a (n-1) + a (n-2) - a (n-3) := by
    simp (disch := omega) only [count]
    omega
  refine ⟨recn,?_,?_,?_⟩
  · intro n hn
    have card (k : ℕ) : Nat.count p k = (2*k+1)/3 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Nat.count_succ,ih]
        unfold p
        split_ifs <;> omega
    have h : p (n+n/2-1) := by unfold p; omega
    have v := Nat.nth_count h
    rw [card,show (2*(n+n/2-1)+1)/3=n-1 by omega] at v
    rw [count n (by omega),a007494]
    exact congrArg Nat.cast v.symm
  · rw [show ((1-X)^2*(1+X) : ℚ⟦X⟧) = 1-X^1-X^2+X^3 by ring]
    ext n
    simp only [mul_add,mul_sub,mul_one,map_add,map_sub,coeff_mul_X_pow',
      coeff_mk,coeff_one,coeff_X_pow]
    by_cases h : n < 5
    · interval_cases n <;> norm_num [show a 0 = 1 by decide,show a 1 = 1 by decide,
        show a 2 = 2 by decide,show a 3 = 3 by decide,show a 4 = 5 by decide]
    · simp (disch := omega) only [if_pos,if_neg]
      have e := recn n (by omega)
      qify at e
      linarith
  · intro x
    have e (y : ℝ) : HasSum (fun n : ℕ => y^n / n.factorial) (Real.exp y) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp y
    have t : HasSum (fun n : ℕ => (n:ℝ)*x^n / n.factorial) (x*Real.exp x) := by
      have h : HasSum (fun n : ℕ => (↑(n+1:ℕ):ℝ)*x^(n+1) / (n+1).factorial) (x*Real.exp x) := by
        refine ((e x).mul_left x).congr_fun fun n => ?_
        rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
        have hn : (↑(n+1:ℕ):ℝ) ≠ 0 := by positivity
        field_simp
      simpa using (HasSum.zero_add (f := fun n : ℕ => (n:ℝ)*x^n / n.factorial) h)
    have comb := ((((t.mul_left (3/2:ℝ)).add ((e x).mul_left (-5/4:ℝ))).add
      ((e (-x)).mul_left (1/4:ℝ))).add (hasSum_ite_eq 0 (2:ℝ))).add (hasSum_ite_eq 1 x)
    rw [show 2 + x + (3*x/2-1)*Real.cosh x + 3*(x-1)*Real.sinh x/2 =
      3/2*(x*Real.exp x) + -5/4*Real.exp x + 1/4*Real.exp (-x) + 2 + x by
        rw [Real.cosh_eq,Real.sinh_eq]; ring]
    refine comb.congr_fun fun n => ?_
    by_cases h : n < 2
    · interval_cases n <;> norm_num [show a 0 = 1 by decide,show a 1 = 1 by decide]
      ring
    have v : (4:ℤ)*a n = 6*n-5+(-1:ℤ)^n := by
      rw [count n (by omega)]
      rcases Nat.even_or_odd n with h|h
      · rw [h.neg_one_pow]; have := Nat.even_iff.mp h; omega
      · rw [h.neg_one_pow]; have := Nat.odd_iff.mp h; omega
    have t : (4:ℝ)*a n = 6*n-5+(-1:ℝ)^n := by exact_mod_cast v
    simp (disch := omega) only [if_neg, add_zero, neg_eq_neg_one_mul x, mul_pow]
    linear_combination x^n/(4*n.factorial) * t
