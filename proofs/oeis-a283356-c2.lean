import OMAStatements.S_oeis_a283356_c2

open OMA.S_oeis_a283356_c2

private theorem reflectY (t : ℕ) (x y : ℤ) : state 621 t x (-y) = state 621 t x y := by
  induction t generalizing x y with
  | zero => simp [state]
  | succ t ih =>
    simp only [state, show -y - 1 = -(y + 1) by omega,
      show -y + 1 = -(y - 1) by omega, ih]
    congr 2 <;> omega

private theorem reflectX (t : ℕ) (x y : ℤ) : state 621 t (-x) y = state 621 t x y := by
  induction t generalizing x y with
  | zero => simp [state]
  | succ t ih =>
    simp only [state, show -x - 1 = -(x + 1) by omega,
      show -x + 1 = -(x - 1) by omega, ih]
    congr 2 <;> omega

private def background : ℕ → Bool
  | 0 => false
  | _+1 => true

private theorem exterior (t : ℕ) (x y : ℤ) (h : (t : ℤ) < x + y) :
    state 621 t x y = background t := by
  induction t generalizing x y with
  | zero =>
    simp only [state]
    have hh : ¬ (x = 0 ∧ y = 0) := by omega
    simp [hh, background]
  | succ t ih =>
    simp only [state, ih x y (by omega), ih (x-1) y (by omega),
      ih (x+1) y (by omega), ih x (y-1) (by omega), ih x (y+1) (by omega)]
    cases t <;> simp only [background] <;> decide

private def strip (p : ℕ) (k : ℤ) (y : ℕ) : Bool :=
  if k < y then true else
    (if k = 0 then 1 else if k = 1 then 2 else if k = 2 then
      if p % 2 = 0 then 4 else 7
    else if k = 3 then
      if p = 0 then 10 else if p = 1 then 15 else if p = 2 then 14 else 11
    else if p = 0 then 17 else if p = 3 then 31 else 29 : ℕ).testBit y

set_option maxRecDepth 4096 in
private theorem front (t : ℕ) (ht : 5 ≤ t) (k : ℤ) (hk : k ≤ 4) (y : ℕ) :
    state 621 t ((t : ℤ) - k) y = strip (t % 4) k y := by
  induction t, ht using Nat.le_induction generalizing k y with
  | base =>
    by_cases he : k < (y : ℤ)
    · rw [exterior 5 _ _ (by omega)]
      simp [strip, he, background]
    have hk0 : 0 ≤ k := by omega
    have hy : y ≤ 4 := by omega
    interval_cases k <;> interval_cases y <;> first | omega | decide
  | succ t ht ih =>
    by_cases he : k < (y : ℤ)
    · rw [exterior (t+1) _ _ (by omega)]
      simp [strip, he, background]
    have hk0 : 0 ≤ k := by omega
    have hy : y ≤ 4 := by omega
    have step : (t+1) % 4 = (t % 4 + 1) % 4 := by omega
    have hp : t % 4 < 4 := Nat.mod_lt _ (by decide)
    rw [step]
    simp only [state]
    rw [show ((↑(t+1) : ℤ) - k) = (t : ℤ) - (k - 1) by omega,
      show (t : ℤ) - (k - 1) - 1 = (t : ℤ) - k by omega,
      show (t : ℤ) - (k - 1) + 1 = (t : ℤ) - (k - 2) by omega,
      ih (k-1) (by omega) y, ih k hk y, ih (k-2) (by omega) y,
      show (y : ℤ) + 1 = ↑(y+1) by omega, ih (k-1) (by omega) (y+1)]
    cases y with
    | zero =>
      rw [show ((↑(0 : ℕ) : ℤ) - 1) = -(↑(1 : ℕ) : ℤ) by decide,
        reflectY, ih (k-1) (by omega) 1]
      interval_cases k <;> interval_cases (t % 4) <;> decide
    | succ y =>
      have hy' : y ≤ 3 := by omega
      rw [show ((↑(y+1) : ℤ) - 1) = (y : ℤ) by omega, ih (k-1) (by omega) y]
      interval_cases k <;> interval_cases y <;> interval_cases (t % 4) <;> first | omega | decide

private theorem swapCoords (t : ℕ) (x y : ℤ) : state 621 t x y = state 621 t y x := by
  induction t generalizing x y with
  | zero => simp [state, and_comm]
  | succ t ih =>
    simp only [state, ih x y, ih (x-1) y, ih (x+1) y, ih x (y-1), ih x (y+1)]
    congr 2 <;> omega

private theorem stable (t : ℕ) (ht : 6 ≤ t) :
    state 621 t 0 0 = false ∧ state 621 t 1 1 = false ∧
    ∀ x : ℤ, 1 ≤ x → x ≤ (t : ℤ) - 4 → state 621 t x 0 = true := by
  induction t, ht using Nat.le_induction with
  | base =>
    refine ⟨by decide, by decide, ?_⟩
    intro x hx hx'
    interval_cases x <;> decide
  | succ t ht ih =>
    obtain ⟨h0, hd, hi⟩ := ih
    have h1 := hi 1 (by omega) (by omega)
    have h2 := hi 2 (by omega) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · simp only [state, h0, show (0 : ℤ) - 1 = -1 by decide, reflectX, zero_add,
        reflectY, swapCoords t 0 1, h1]
      rfl
    · simp only [state, hd, show (1 : ℤ) - 1 = 0 by decide, swapCoords t 0 1,
        show (1 : ℤ) + 1 = 2 by decide, swapCoords t 1 2, h1]
      cases state 621 t 2 1 <;> rfl
    · intro x hx hx'
      obtain h | h | h | h : x = 1 ∨ x = (t : ℤ) - 3 ∨ x = (t : ℤ) - 4 ∨ (2 ≤ x ∧ x ≤ (t : ℤ) - 5) := by omega
      · subst x
        simp only [state, h1, show (1 : ℤ) - 1 = 0 by decide, h0,
          show (1 : ℤ) + 1 = 2 by decide, h2, hd]
        rw [show (0 : ℤ) - 1 = -1 by decide, reflectY, hd, show (0 : ℤ) + 1 = 1 by decide, hd]
        rfl
      · subst x
        rw [show (t : ℤ) - 3 = (↑(t+1) : ℤ) - 4 by omega]
        rw [show (0 : ℤ) = ↑(0 : ℕ) by decide, front _ (by omega) 4 (by decide) 0]
        have hp : (t+1) % 4 < 4 := Nat.mod_lt _ (by decide)
        interval_cases ((t+1) % 4) <;> decide
      · subst x
        have hl := hi ((t : ℤ) - 4 - 1) (by omega) (by omega)
        rw [state]
        simp only [hi _ (by omega) (by omega), hl]
        rw [show (t : ℤ) - 4 + 1 = (t : ℤ) - 3 by omega,
          show (0 : ℤ) - 1 = -1 by decide, reflectY,
          show (0 : ℤ) + 1 = 1 by decide, show (0 : ℤ) = ↑(0 : ℕ) by decide,
          show (1 : ℤ) = ↑(1 : ℕ) by decide,
          front t (by omega) 3 (by decide) 0, front t (by omega) 4 (by decide) 1]
        have hp : t % 4 < 4 := Nat.mod_lt _ (by decide)
        interval_cases (t % 4) <;> decide
      · rw [state, hi x hx (by omega), hi (x-1) (by omega) (by omega), hi (x+1) (by omega) (by omega),
          show (0 : ℤ) - 1 = -1 by decide, reflectY, show (0 : ℤ) + 1 = 1 by decide]
        cases state 621 t x 1 <;> rfl

private theorem geometric (n : ℕ) : 9 * (∑ k ∈ Finset.range n, (10 : ℤ)^k) = 10^n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private theorem closed (n : ℕ) (hn : 5 ≤ n) :
    9 * a n = 10^n - (if n % 2 = 0 then 9991 else 91) := by
  by_cases h5 : n = 5
  · subst n
    decide
  have hs := stable n (by omega)
  let f (k : ℕ) : ℤ := (state 621 n ((n-k : ℕ) : ℤ) 0).toNat * 10^k
  let g (k : ℕ) : ℤ := 10^k
  have hsum : a n = ∑ k ∈ Finset.range n, f k := by
    calc
      a n = ∑ k ∈ Finset.range (n+1), f k := by
        unfold a digits
        rw [← Finset.sum_range_reflect f (n+1)]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        simp only [f, Nat.add_sub_cancel]
        rw [show n - (n-i) = i by omega]
      _ = _ := by
        rw [Finset.sum_range_succ]
        simp [f, hs.1]
  have splitSum (u : ℕ → ℤ) :
      (∑ k ∈ Finset.range n, u k) =
      (∑ k ∈ Finset.range 4, u k) + ∑ k ∈ Finset.range (n-4), u (4+k) := by
    simpa only [show 4 + (n-4) = n by omega] using Finset.sum_range_add u 4 (n-4)
  have heq : (∑ k ∈ Finset.range (n-4), f (4+k)) =
      ∑ k ∈ Finset.range (n-4), g (4+k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    simp [f, g, hs.2.2 (↑(n-(4+k))) (by omega) (by omega)]
  have small (k : ℕ) (hk : k ≤ 3) :
      f k = (strip (n % 4) k 0).toNat * (10 : ℤ)^k := by
    unfold f
    rw [show ((n-k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) by omega,
      show (0 : ℤ) = ↑(0 : ℕ) by decide, front n hn k (by omega) 0]
  have hp : n % 4 < 4 := Nat.mod_lt _ (by decide)
  have hm : n % 2 = n % 4 % 2 := by omega
  have hl : (∑ k ∈ Finset.range 4, f k) =
      (∑ k ∈ Finset.range 4, g k) - (if n % 2 = 0 then 1110 else 10) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [small 0 (by decide), small 1 (by decide), small 2 (by decide), small 3 (by decide)]
    rw [hm]
    interval_cases (n % 4) <;> decide
  have hg := geometric n
  change 9 * (∑ k ∈ Finset.range n, g k) = _ at hg
  rw [hsum, splitSum f, heq, hl]
  rw [splitSum g] at hg
  split_ifs at * <;> omega

private theorem recur (n : ℕ) (hn : 7 < n) :
    a n = 10 * a (n-1) + a (n-2) - 10 * a (n-3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+8 := ⟨n-8, by omega⟩
  have h0 := closed (m+8) (by omega)
  have h1 := closed (m+7) (by omega)
  have h2 := closed (m+6) (by omega)
  have h3 := closed (m+5) (by omega)
  rw [show (m+8)-1 = m+7 by omega, show (m+8)-2 = m+6 by omega,
    show (m+8)-3 = m+5 by omega]
  rw [show (m+8)%2 = (m+6)%2 by omega] at h0
  rw [show (m+7)%2 = (m+5)%2 by omega] at h1
  rw [show m+8 = m+5+1+1+1 by omega] at h0
  rw [show m+7 = m+5+1+1 by omega] at h1
  rw [show m+6 = m+5+1 by omega] at h2
  simp only [pow_succ] at h0 h1 h2 h3
  linarith only [h0, h1, h2, h3]

open PowerSeries in
private theorem gf :
    (mk a * ((1 - X) * (1 + X) * (1 - 10 * X)) =
      1 - 9 * X - 10 * X ^ 2 + 1100 * X ^ 3 - 1000 * X ^ 4 - 90000 * X ^ 5 + 100000 * X ^ 7) := by
  have den : (1 - X) * (1 + X) * (1 - 10 * X) =
      (1 - C (10 : ℤ) * X^1 - X^2 + C 10 * X^3) := by simp; ring
  have num : 1 - 9 * X - 10 * X ^ 2 + 1100 * X ^ 3 - 1000 * X ^ 4 - 90000 * X ^ 5 + 100000 * X ^ 7 =
      (1 - C (9 : ℤ) * X^1 - C 10 * X^2 + C 1100 * X^3 - C 1000 * X^4 - C 90000 * X^5 + C 100000 * X^7) := by simp
  rw [den, num]
  ext n
  have hv : coeff n (mk a * ((1 - C (10 : ℤ) * X^1 - X^2 + C 10 * X^3))) =
      a n - (if 1 ≤ n then a (n-1) * 10 else 0) -
        (if 2 ≤ n then a (n-2) else 0) + (if 3 ≤ n then a (n-3) * 10 else 0) := by
    simp only [mul_add, mul_sub, mul_one, map_add, map_sub, ← mul_assoc,
      coeff_mul_X_pow', coeff_mul_C, coeff_mk]
  rw [hv]
  simp only [map_add, map_sub, coeff_one, coeff_C_mul_X_pow]
  by_cases hb : n < 8
  · interval_cases n <;> decide
  have hr := recur n (by omega)
  simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega,
    show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 7 by omega,
    show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega]
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a283356_c2.main := by
  refine ⟨gf, ?_, ?_, recur⟩
  · intro n hn h
    have hc : (9 : ℚ) * (a n : ℚ) = 10^n - 9991 := by
      exact_mod_cast (by simpa [h] using closed n hn : 9 * a n = 10^n - 9991)
    apply (eq_div_iff (by norm_num)).2
    linarith
  · intro n hn h
    have hc : (9 : ℚ) * (a n : ℚ) = 10^n - 91 := by
      exact_mod_cast (by simpa [h] using closed n hn : 9 * a n = 10^n - 91)
    apply (eq_div_iff (by norm_num)).2
    linarith
