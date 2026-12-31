import OMAStatements.S_oeis_a287190_c2

open OMA.S_oeis_a287190_c2 PowerSeries

private def step (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  (253 : ℕ).testBit ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat))

private def oddState (x y : ℤ) : Bool := decide (1 < |x| + |y|)
private def evenState (x y : ℤ) : Bool := decide (|x| + |y| ≤ 2)

private theorem far (n : ℕ) (x y : ℤ)
    (h : (n : ℤ) < x ∨ x < -(n : ℤ) ∨ (n : ℤ) < y ∨ y < -(n : ℤ)) :
    state 253 n x y = decide (n % 2 = 1) := by
  induction n generalizing x y with
  | zero =>
    simp [state]
    omega
  | succ n ih =>
    change step (state 253 n) x y = _
    unfold step
    rw [ih x y (by omega), ih (x-1) y (by omega), ih (x+1) y (by omega),
        ih x (y-1) (by omega), ih x (y+1) (by omega)]
    by_cases hn : n % 2 = 1
    · have hs : (n + 1) % 2 ≠ 1 := by omega
      simp [hn, hs] <;> decide
    · have hs : (n + 1) % 2 = 1 := by omega
      simp [hn, hs] <;> decide

private theorem large (x y : ℤ) (h : x < -2 ∨ 2 < x ∨ y < -2 ∨ 2 < y) :
    2 < |x| + |y| := by
  by_contra! hs
  have ha : |x| ≤ 2 := by have := abs_nonneg y; omega
  have hb : |y| ≤ 2 := by have := abs_nonneg x; omega
  have hx := abs_le.mp ha
  have hy := abs_le.mp hb
  omega

private theorem baseOdd : state 253 3 = oddState := by
  funext x y
  by_cases hx : -3 ≤ x ∧ x ≤ 3
  · by_cases hy : -3 ≤ y ∧ y ≤ 3
    · obtain ⟨hx₁,hx₂⟩ := hx
      obtain ⟨hy₁,hy₂⟩ := hy
      interval_cases x <;> interval_cases y <;> decide
    · rw [far 3 x y (by omega)]
      have hy' := large x y (by omega)
      simp [oddState, show 1 < |x| + |y| by omega]
  · rw [far 3 x y (by omega)]
    have hx' := large x y (by omega)
    simp [oddState, show 1 < |x| + |y| by omega]

private theorem transition (x y : ℤ) :
    step oddState x y = evenState x y ∧ step evenState x y = oddState x y := by
  by_cases h : (-3 ≤ x ∧ x ≤ 3) ∧ (-3 ≤ y ∧ y ≤ 3)
  · obtain ⟨⟨hx₁,hx₂⟩,⟨hy₁,hy₂⟩⟩ := h
    interval_cases x <;> interval_cases y <;> decide
  · have v (u w : ℤ) (hw : u < -2 ∨ 2 < u ∨ w < -2 ∨ 2 < w) :
        oddState u w = true ∧ evenState u w = false := by
      have hl := large u w hw
      simp [oddState, evenState, show 1 < |u| + |w| by omega,
        show ¬ |u| + |w| ≤ 2 by omega]
    have p := v x y (by omega)
    have q := v (x-1) y (by omega)
    have r := v (x+1) y (by omega)
    have s := v x (y-1) (by omega)
    have t := v x (y+1) (by omega)
    rw [step, step, p.1, p.2, q.1, q.2, r.1, r.2, s.1, s.2, t.1, t.2]
    decide

private theorem stepOdd : step oddState = evenState :=
  funext fun x => funext fun y => (transition x y).1
private theorem stepEven : step evenState = oddState :=
  funext fun x => funext fun y => (transition x y).2

private theorem pattern (k : ℕ) :
    state 253 (k+3) = if (k+3) % 2 = 1 then oddState else evenState := by
  induction k with
  | zero => exact baseOdd
  | succ k ih =>
    change step (state 253 (k+3)) = _
    rw [ih]
    by_cases h : (k+3) % 2 = 1
    · have h' : (k+1+3) % 2 ≠ 1 := by omega
      simp [h, h', stepOdd]
    · have h' : (k+1+3) % 2 = 1 := by omega
      simp [h, h', stepEven]

private theorem evenDigits (n : ℕ) (hn : 2 < n) (he : n % 2 = 0) : a n = 11 := by
  have hp := pattern (n-3)
  rw [Nat.sub_add_cancel (by omega : 3 ≤ n)] at hp
  simp [show n % 2 ≠ 1 by omega] at hp
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  unfold a digits
  rw [hp, Finset.sum_range_succ, Finset.sum_range_succ]
  have hz : (∑ i ∈ Finset.range k,
      ((evenState ((i : ℤ) - (k+1 : ℕ)) ((i : ℤ) - (k+1 : ℕ))).toNat : ℤ) *
        10 ^ (k+1-i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hi'' : (i : ℤ) - (k + 1 : ℤ) ≤ 0 := by omega
    have hd : ¬ |(i : ℤ) - (k+1 : ℤ)| + |(i : ℤ) - (k+1 : ℤ)| ≤ 2 := by
      rw [abs_of_nonpos hi'']
      omega
    simp [evenState, hd]
  rw [hz]
  norm_num [evenState, Nat.cast_add]

private theorem geom (n : ℕ) :
    9 * (∑ i ∈ Finset.range n, (10 : ℤ) ^ (n-i)) = 10 * (10^n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show n+1-n = 1 by omega]
    have hh : (∑ i ∈ Finset.range n, (10 : ℤ) ^ (n+1-i)) =
        (∑ i ∈ Finset.range n, (10 : ℤ) ^ (n-i)) * 10 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [show n+1-i = n-i+1 by have := Finset.mem_range.mp hi; omega, pow_succ]
    rw [hh, pow_succ (10 : ℤ) n]
    linarith

private theorem oddDigits (n : ℕ) (hn : 2 < n) (ho : n % 2 = 1) :
    9 * a n = 10 * (10^n - 1) := by
  have hp := pattern (n-3)
  rw [Nat.sub_add_cancel (by omega : 3 ≤ n)] at hp
  simp [ho] at hp
  unfold a digits
  rw [hp, Finset.sum_range_succ]
  have hz : oddState ((n : ℤ) - n) ((n : ℤ) - n) = false := by simp [oddState]
  simp only [hz, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
  rw [← geom n]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hd : 1 < |(i : ℤ) - n| + |(i : ℤ) - n| := by
    rw [abs_of_nonpos (by omega)]
    omega
  simp [oddState, hd]

private theorem rec (n : ℕ) (hn : 6 < n) :
    a n = 101 * a (n-2) - 100 * a (n-4) := by
  by_cases h : n % 2 = 0
  · rw [evenDigits n (by omega) h, evenDigits (n-2) (by omega) (by omega),
      evenDigits (n-4) (by omega) (by omega)]
    decide
  · have h₀ := oddDigits n (by omega) (by omega)
    have h₂ := oddDigits (n-2) (by omega) (by omega)
    have h₄ := oddDigits (n-4) (by omega) (by omega)
    have hp₀ : (10 : ℤ)^n = 10^(n-4) * 10^4 :=
      (congrArg ((10 : ℤ) ^ ·) (show n = n-4+4 by omega)).trans (pow_add ..)
    have hp₂ : (10 : ℤ)^(n-2) = 10^(n-4) * 10^2 :=
      (congrArg ((10 : ℤ) ^ ·) (show n-2 = n-4+2 by omega)).trans (pow_add ..)
    rw [hp₀] at h₀
    rw [hp₂] at h₂
    norm_num at h₀ h₂
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a287190_c2.main := by
  refine ⟨?_, evenDigits, ?_, rec⟩
  · have hd : (1-X) * (1+X) * (1-10*X) * (1+10*X) =
        (1 - (101 : ℤ⟦X⟧) * X^2 + 100 * X^4) := by ring
    rw [hd]
    ext n
    push_cast
    simp only [mul_add, mul_sub, mul_one, map_add, map_sub]
    rw [← map_ofNat (C (R := ℤ)) 10, ← map_ofNat (C (R := ℤ)) 101,
      ← map_ofNat (C (R := ℤ)) 100, ← map_ofNat (C (R := ℤ)) 111,
      ← map_ofNat (C (R := ℤ)) 1100]
    simp only [← mul_assoc, coeff_mul_X_pow', coeff_mul_C, coeff_mk, coeff_C_mul,
      coeff_X, coeff_one, coeff_C]
    by_cases hn : n ≤ 6
    · have h0 : a 0 = 1 := by decide
      have h1 : a 1 = 10 := by decide
      have h2 : a 2 = 0 := by decide
      have h3 : a 3 = 1110 := by
        have h := oddDigits 3 (by decide) (by decide)
        norm_num at h
        linarith
      have h4 := evenDigits 4 (by decide) (by decide)
      have h5 : a 5 = 111110 := by
        have h := oddDigits 5 (by decide) (by decide)
        norm_num at h
        linarith
      have h6 := evenDigits 6 (by decide) (by decide)
      interval_cases n <;> norm_num [h0, h1, h2, h3, h4, h5, h6]
    · have hr := rec n (by omega)
      simp only [if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega),
        if_pos (show 4 ≤ n by omega), if_pos (show 6 ≤ n by omega),
        if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
        if_neg (show n-2 ≠ 0 by omega), if_neg (show n-3 ≠ 0 by omega),
        if_neg (show n-4 ≠ 0 by omega), if_neg (show n-6 ≠ 0 by omega)]
      linarith
  · intro n hn ho
    have h := oddDigits n hn ho
    have hq : 9 * (a n : ℚ) = 10 * (10^n - 1) := by exact_mod_cast h
    linarith
