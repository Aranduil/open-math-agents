import OMAStatements.S_oeis_a285645_c2

open OMA.S_oeis_a285645_c2
open PowerSeries

private def E (k x y : ℤ) : Prop :=
  ((x = 0 ∨ y = 0) ∧ x + y ≤ k) ∨ (3 ≤ k ∧ x = 1 ∧ y = 1)

private def O (k x y : ℤ) : Prop :=
  (x ≤ 1 ∨ y ≤ 1) ∧ x + y ≤ k

private instance (k x y : ℤ) : Decidable (E k x y) := by unfold E; infer_instance
private instance (k x y : ℤ) : Decidable (O k x y) := by unfold O; infer_instance

private def mag (x : ℤ) : ℤ := if 0 ≤ x then x else -x
private def down (x : ℤ) : ℤ := if x = 0 then 1 else x - 1

private def localRule (c l r d u : Bool) : Bool :=
  (65 : ℕ).testBit (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

private theorem rule (c l r d u : Bool) :
    localRule c l r d u =
      (!c && decide (l.toNat + r.toNat + d.toNat + u.toNat = 0 ∨
        l.toNat + r.toNat + d.toNat + u.toNat = 3)) := by
  cases c <;> cases l <;> cases r <;> cases d <;> cases u <;> decide

private theorem mag_pair (x : ℤ) :
    (mag (x-1) = down (mag x) ∧ mag (x+1) = mag x + 1) ∨
    (mag (x+1) = down (mag x) ∧ mag (x-1) = mag x + 1) := by
  unfold mag down
  split <;> split <;> split <;> split <;> omega

private theorem mag_nonneg (x : ℤ) : 0 ≤ mag x := by unfold mag; split <;> omega

private theorem ordered_step (p : ℤ → ℤ → Bool) (x y : ℤ) :
    localRule (p (mag x) (mag y)) (p (mag (x-1)) (mag y)) (p (mag (x+1)) (mag y))
      (p (mag x) (mag (y-1))) (p (mag x) (mag (y+1))) =
    localRule (p (mag x) (mag y)) (p (down (mag x)) (mag y)) (p (mag x+1) (mag y))
      (p (mag x) (down (mag y))) (p (mag x) (mag y+1)) := by
  rcases mag_pair x with h | h <;> rcases mag_pair y with j | j <;>
    rw [h.1, h.2, j.1, j.2] <;> unfold localRule <;>
    ac_rfl

private theorem bool_val (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
  split <;> simp_all

set_option maxHeartbeats 2000000 in
private theorem eo (k x y : ℤ) (hk : 0 ≤ k) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    localRule (decide (E k x y)) (decide (E k (down x) y)) (decide (E k (x+1) y))
      (decide (E k x (down y))) (decide (E k x (y+1))) = !decide (O (k+1) x y) := by
  simp only [rule, ← decide_not, ← Bool.decide_and, bool_val, decide_eq_decide]
  by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0 <;>
    simp only [down, hx0, hy0, if_true, if_false, E, O] <;> split_ifs <;> simp_all <;> omega

set_option maxHeartbeats 2000000 in
private theorem oe (k x y : ℤ) (hk : 1 ≤ k) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    localRule (!decide (O k x y)) (!decide (O k (down x) y)) (!decide (O k (x+1) y))
      (!decide (O k x (down y))) (!decide (O k x (y+1))) = decide (E k x y) := by
  simp only [rule, Bool.not_not, ← decide_not, ← Bool.decide_and, bool_val, decide_eq_decide]
  by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0 <;>
    simp only [down, hx0, hy0, if_true, if_false, E, O] <;> split_ifs <;> simp_all <;> (first | omega | (split_ifs <;> simp_all <;> omega))

private theorem oddStep (k : ℕ)
    (h : ∀ x y : ℤ, state 65 (2*k) x y = decide (E k (mag x) (mag y))) (x y : ℤ) :
    state 65 (2*k+1) x y = !decide (O ((k : ℤ)+1) (mag x) (mag y)) := by
  change localRule (state 65 (2*k) x y) (state 65 (2*k) (x-1) y)
    (state 65 (2*k) (x+1) y) (state 65 (2*k) x (y-1)) (state 65 (2*k) x (y+1)) = _
  simp only [h, ordered_step (fun a b => decide (E k a b))]
  exact eo _ _ _ (by omega) (mag_nonneg _) (mag_nonneg _)

private theorem evenState (k : ℕ) (x y : ℤ) :
    state 65 (2*k) x y = decide (E k (mag x) (mag y)) := by
  induction k generalizing x y with
  | zero =>
    simp only [state, Nat.mul_zero, Nat.cast_zero, decide_eq_decide]
    unfold E mag
    split <;> split <;> omega
  | succ k ih =>
    rw [show 2*(k+1) = (2*k+1)+1 by omega]
    change localRule (state 65 (2*k+1) x y) (state 65 (2*k+1) (x-1) y)
      (state 65 (2*k+1) (x+1) y) (state 65 (2*k+1) x (y-1))
      (state 65 (2*k+1) x (y+1)) = _
    simp only [oddStep k ih, Nat.cast_succ, ordered_step (fun a b => !decide (O ((k : ℤ)+1) a b))]
    exact oe _ _ _ (by omega) (mag_nonneg _) (mag_nonneg _)

private theorem readDigits (n : ℕ) :
    a n = ∑ j ∈ Finset.range (n+1), ((state 65 n (-(j : ℤ)) (-(j : ℤ))).toNat : ℤ) * 2^j := by
  unfold a digits
  conv_rhs => rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  simp only [Nat.add_sub_cancel]
  rw [show ((i : ℤ) - n) = -((n-i : ℕ) : ℤ) by omega]

private theorem maskSum (n : ℕ) (b : Prop) [Decidable b] (h : b → 1 ≤ n) :
    (∑ j ∈ Finset.range (n+1), if j = 0 ∨ (b ∧ j = 1) then (2 : ℤ)^j else 0) =
      1 + (if b then 2 else 0) := by
  have eq (j : ℕ) : (if j = 0 ∨ (b ∧ j = 1) then (2 : ℤ)^j else 0) =
      (if j = 0 then 1 else 0) + (if b then if j = 1 then 2 else 0 else 0) := by
    split_ifs <;> subst_vars <;> norm_num at * <;> tauto
  simp only [eq, Finset.sum_add_distrib]
  by_cases hb : b
  · simp [hb, Finset.sum_ite_eq', Finset.mem_range, show 1 < n+1 by have := h hb; omega]
  · simp [hb, Finset.sum_ite_eq']

private theorem mag_neg_nat (j : ℕ) : mag (-(j : ℤ)) = j := by
  unfold mag
  split <;> omega

private theorem aEven (k : ℕ) : a (2*k) = 1 + (if 3 ≤ k then 2 else 0) := by
  rw [readDigits]
  simp only [evenState, mag_neg_nat, bool_val]
  rw [← maskSum (2*k) (3 ≤ k) (by omega)]
  apply Finset.sum_congr rfl
  intro j _
  have h : E (k : ℤ) j j ↔ j = 0 ∨ (3 ≤ k ∧ j = 1) := by unfold E; omega
  rw [if_congr h rfl rfl]
  split <;> simp_all

private theorem aOdd (k : ℕ) : a (2*k+1) = 2^(2*k+2) - 2 - (if 1 ≤ k then 2 else 0) := by
  rw [readDigits]
  simp only [oddStep k (evenState k), mag_neg_nat, ← decide_not, bool_val]
  have term (j : ℕ) : O ((k : ℤ)+1) j j ↔ j = 0 ∨ (1 ≤ k ∧ j = 1) := by unfold O; omega
  simp only [term]
  conv_lhs =>
    congr
    · skip
    · ext j
      rw [show ((↑(if ¬(j = 0 ∨ 1 ≤ k ∧ j = 1) then 1 else 0 : ℕ) : ℤ) * 2^j) =
        (2 : ℤ)^j - (if j = 0 ∨ 1 ≤ k ∧ j = 1 then (2 : ℤ)^j else 0) by
          by_cases h : j = 0 ∨ 1 ≤ k ∧ j = 1 <;> simp [h]]
  rw [Finset.sum_sub_distrib, maskSum _ _ (by omega)]
  have h := geom_sum_mul (2 : ℤ) (2*k+1+1)
  norm_num at h
  rw [h]
  ring

private theorem evenValue (n : ℕ) (h : 4 < n) (p : n % 2 = 0) : a n = 3 := by
  rw [show n = 2*(n/2) by omega, aEven, if_pos (by omega : 3 ≤ n/2)]
  norm_num

private theorem oddValue (n : ℕ) (h : 4 < n) (p : n % 2 = 1) : a n = 2 * (2^n - 2) := by
  rw [show n = 2*(n/2)+1 by omega, aOdd, if_pos (by omega : 1 ≤ n/2)]
  rw [show 2*(n/2)+2 = (2*(n/2)+1)+1 by omega, pow_succ]
  ring

private theorem recurrence (n : ℕ) (h : 8 < n) : a n = 5*a (n-2) - 4*a (n-4) := by
  by_cases p : n % 2 = 0
  · rw [evenValue n (by omega) p, evenValue (n-2) (by omega) (by omega),
        evenValue (n-4) (by omega) (by omega)]
    norm_num
  · rw [oddValue n (by omega) (by omega), oddValue (n-2) (by omega) (by omega),
        oddValue (n-4) (by omega) (by omega)]
    rw [show n = (n-4)+4 by omega, show (n-4)+4-2 = (n-4)+2 by omega,
        show (n-4)+4-4 = n-4 by omega, pow_add, pow_add]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a285645_c2.main := by
  refine ⟨?_, evenValue, oddValue, recurrence⟩
  have den : ((1-X)*(1+X)*(1-2*X)*(1+2*X) : ℤ⟦X⟧) = 1-C 5*X^2+C 4*X^4 := by
    norm_num
    ring
  have num : (1+2*X-4*X^2+2*X^3+8*X^5+2*X^6-8*X^8 : ℤ⟦X⟧) =
      1+C 2*X^1-C 4*X^2+C 2*X^3+C 8*X^5+C 2*X^6-C 8*X^8 := by norm_num
  have rearr : mk a * (1-C 5*X^2+C 4*X^4) =
      mk a - C 5*(mk a*X^2) + C 4*(mk a*X^4) := by ring
  rw [den, num, rearr]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, coeff_C_mul_X_pow]
  simp only [coeff_mk, coeff_C_mul, coeff_mul_X_pow', coeff_one]
  by_cases hn : 8 < n
  · simp only [if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
      if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 5 by omega),
      if_neg (show n ≠ 6 by omega), if_neg (show n ≠ 8 by omega),
      if_pos (show 2 ≤ n by omega), if_pos (show 4 ≤ n by omega)]
    linarith [recurrence n hn]
  · have h0 := aEven 0
    have h1 := aOdd 0
    have h2 := aEven 1
    have h3 := aOdd 1
    have h4 := aEven 2
    have h5 := aOdd 2
    have h6 := aEven 3
    have h7 := aOdd 3
    have h8 := aEven 4
    norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8
    interval_cases n <;> norm_num [h0, h1, h2, h3, h4, h5, h6, h7, h8]
