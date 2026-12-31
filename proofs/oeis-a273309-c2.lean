import OMAStatements.S_oeis_a273309_c2

open OMA.S_oeis_a273309_c2 PowerSeries

private def pat (b : Bool) (x y : ℤ) : Bool :=
  decide (x ≤ -2 ∨ 2 ≤ x ∨ y ≤ -2 ∨ 2 ≤ y) ||
    (decide (x = 0 ∧ y = 0) && b)

private theorem zones (x : ℤ) :
    x ≤ -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ 3 ≤ x := by omega

private theorem patOutside (b : Bool) (x y : ℤ)
    (h : x ≤ -2 ∨ 2 ≤ x ∨ y ≤ -2 ∨ 2 ≤ y) : pat b x y = true := by
  simp [pat, h]

private theorem firstOutside (x y : ℤ)
    (h : x ≤ -2 ∨ 2 ≤ x ∨ y ≤ -2 ∨ 2 ≤ y) : state 641 1 x y = true := by
  have z (u v : ℤ) (huv : u ≠ 0 ∨ v ≠ 0) : state 641 0 u v = false := by
    simp [state, show ¬(u = 0 ∧ v = 0) by omega]
  rw [state, z x y (by omega), z (x-1) y (by omega), z (x+1) y (by omega),
    z x (y-1) (by omega), z x (y+1) (by omega)] <;> rfl

private theorem start (x y : ℤ) : state 641 2 x y = pat true x y := by
  rcases zones x with hx|hx|hx|hx|hx|hx|hx <;>
    rcases zones y with hy|hy|hy|hy|hy|hy|hy
  all_goals first
    | subst x; subst y; rfl
    | rw [state, firstOutside x y (by omega), firstOutside (x-1) y (by omega),
        firstOutside (x+1) y (by omega), firstOutside x (y-1) (by omega),
        firstOutside x (y+1) (by omega), patOutside true x y (by omega)] <;> rfl

private theorem step (b : Bool) (x y : ℤ) :
    (641 : ℕ).testBit ((pat b x y).toNat + 2 *
      ((pat b (x-1) y).toNat + (pat b (x+1) y).toNat +
       (pat b x (y-1)).toNat + (pat b x (y+1)).toNat)) = pat (!b) x y := by
  rcases zones x with hx|hx|hx|hx|hx|hx|hx <;>
    rcases zones y with hy|hy|hy|hy|hy|hy|hy
  all_goals first
    | subst x; subst y; cases b <;> rfl
    | rw [patOutside b x y (by omega), patOutside b (x-1) y (by omega),
        patOutside b (x+1) y (by omega), patOutside b x (y-1) (by omega),
        patOutside b x (y+1) (by omega), patOutside (!b) x y (by omega)]
      rfl

private theorem form (n : ℕ) (hn : 1 < n) (x y : ℤ) :
    state 641 n x y = pat (decide (n % 2 = 0)) x y := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  clear hn
  induction k generalizing x y with
  | zero => exact start x y
  | succ k ih =>
    have h : (decide ((k + 1 + 2) % 2 = 0) : Bool) = !(decide ((k + 2) % 2 = 0)) := by
      by_cases p : (k+2) % 2 = 0
      · rw [p, show (k+1+2)%2 = 1 by omega]
        rfl
      · rw [show (k+2)%2 = 1 by omega, show (k+1+2)%2 = 0 by omega]
        rfl
    change state 641 ((k + 2) + 1) x y = pat (decide ((k+1+2)%2 = 0)) x y
    rw [state, h]
    simp only [ih]
    exact step _ _ _

private def near (x : ℤ) : ℤ := if -1 ≤ x ∧ x ≤ 1 then 1 else 0
private def zeroAt (x : ℤ) : ℤ := if x = 0 then 1 else 0

private theorem val (b : Bool) (x y : ℤ) :
    ((pat b x y).toNat : ℤ) =
      1 - near x * near y + (b.toNat : ℤ) * (zeroAt x * zeroAt y) := by
  have h : (x ≤ -2 ∨ 2 ≤ x ∨ y ≤ -2 ∨ 2 ≤ y) ↔
      ¬ ((-1 ≤ x ∧ x ≤ 1) ∧ (-1 ≤ y ∧ y ≤ 1)) := by omega
  simp only [pat, h]
  cases b <;> by_cases hx : -1 ≤ x ∧ x ≤ 1 <;> by_cases hy : -1 ≤ y ∧ y ≤ 1 <;>
    by_cases h0 : x = 0 <;> by_cases h1 : y = 0 <;>
    first | omega | simp [near, zeroAt, hx, hy, h0, h1]

private theorem sumNear (n : ℕ) (hn : 1 < n) :
    (∑ i ∈ Finset.range (2*n+1), near ((i : ℤ) - n)) = 3 := by
  have h (i : ℕ) : near ((i : ℤ) - n) =
      (if i = n-1 then 1 else 0) + (if i = n then 1 else 0) +
      (if i = n+1 then 1 else 0) := by
    unfold near
    split_ifs <;> first | omega | rfl
  simp (disch := omega) [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range] <;> split_ifs <;> omega

private theorem sumZero (n : ℕ) :
    (∑ i ∈ Finset.range (2*n+1), zeroAt ((i : ℤ) - n)) = 1 := by
  have h (i : ℕ) : ((i : ℤ) - n = 0) ↔ i = n := by omega
  simp (disch := omega) [zeroAt, h, Finset.sum_ite_eq', Finset.mem_range] <;> omega

private theorem closed (n : ℕ) (hn : 1 < n) :
    a n = 4 * (n : ℤ)^2 + 4*n - 7 - (n%2 : ℕ) := by
  unfold a countOn
  simp only [form n hn, val, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, sumNear n hn, sumZero,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h : ((decide (n % 2 = 0)).toNat : ℤ) = 1 - (n%2 : ℕ) := by
    by_cases p : n%2 = 0
    · simp [p]
    · simp [show n%2 = 1 by omega]
  rw [h]
  push_cast
  ring

private theorem sign (n : ℕ) :
    (-1 : ℚ)^n = if n%2 = 0 then 1 else -1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    split_ifs <;> first | omega | norm_num

private theorem recur (n : ℕ) :
    a (n+6) = 2*a (n+5) - 2*a (n+3) + a (n+2) := by
  rw [closed _ (by omega), closed _ (by omega), closed _ (by omega), closed _ (by omega)]
  by_cases h : n%2 = 0
  · rw [show (n+6)%2 = 0 by omega, show (n+5)%2 = 1 by omega,
      show (n+3)%2 = 1 by omega, show (n+2)%2 = 0 by omega]
    push_cast
    ring
  · rw [show (n+6)%2 = 1 by omega, show (n+5)%2 = 0 by omega,
      show (n+3)%2 = 0 by omega, show (n+2)%2 = 1 by omega]
    push_cast
    ring

private theorem gf :
    PowerSeries.mk a * ((1 - X) ^ 3 * (1 + X)) =
      1 + 2 * X + 9 * X ^ 2 + 8 * X ^ 3 - 4 * X ^ 5 := by
  let s := PowerSeries.mk a
  change s * ((1 - X) ^ 3 * (1 + X)) = _
  have hL : s * ((1 - X) ^ 3 * (1 + X)) =
      s - (s + s) * X + (((s + s) - s * X) * X) * X * X := by ring
  have hR : (1 + 2 * X + 9 * X ^ 2 + 8 * X ^ 3 - 4 * X ^ 5 : PowerSeries ℤ) =
      1 + (C 2 + (C 9 + (C 8 - (C 4 * X) * X) * X) * X) * X := by
    simp only [map_ofNat]
    ring
  have h0 : a 0 = 1 := by decide
  have h1 : a 1 = 4 := by decide
  have h2 : a 2 = 17 := by rw [closed 2 (by decide)]; norm_num
  have h3 : a 3 = 40 := by rw [closed 3 (by decide)]; norm_num
  have h4 : a 4 = 73 := by rw [closed 4 (by decide)]; norm_num
  have h5 : a 5 = 112 := by rw [closed 5 (by decide)]; norm_num
  rw [hL, hR]
  dsimp only [s]
  ext n
  rcases n with _|_|_|_|_|_|n
  all_goals
    simp only [map_add, map_sub, coeff_succ_mul_X, coeff_zero_mul_X,
      coeff_zero_C, coeff_succ_C, coeff_one, coeff_mk]
  all_goals first | norm_num [h0, h1, h2, h3, h4, h5] | skip
  have h := recur n
  change a (n+6) - (a (n+5) + a (n+5)) +
    (a (n+3) + a (n+3) - a (n+2)) = 0
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a273309_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, gf⟩
  · intro n hn
    rw [closed n hn, sign]
    by_cases h : n%2 = 0
    · simp [h]
      push_cast
      ring
    · simp [h, show n%2 = 1 by omega]
      push_cast
      ring
  · intro n hn h
    simpa [h] using closed n hn
  · intro n hn h
    rw [closed n hn, h]
    push_cast
    ring
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k+6 := ⟨n-6, by omega⟩
    rw [show k+6-1 = k+5 by omega, show k+6-3 = k+3 by omega,
      show k+6-4 = k+2 by omega]
    exact recur k
