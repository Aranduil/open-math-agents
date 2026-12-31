import OMAStatements.S_oeis_a280371_c2

open OMA.S_oeis_a280371_c2 PowerSeries


private def tab (n : ℕ) (j y : ℤ) : Bool :=
  (([[(0, 0)],
    [(0, 0), (1, -1), (1, 1), (2, 0)],
    [(0, 0), (2, -2), (2, 0), (2, 2), (4, 0)],
    [(0, 0), (1, -1), (1, 1), (2, -2), (2, 2), (3, -3), (3, 3), (4, -2), (4, 2), (5, -1), (5, 1), (6, 0)],
    [(0, 0), (4, -4), (4, 4), (8, 0)],
    [(0, 0), (1, -1), (1, 1), (2, 0), (4, -4), (4, 4), (5, -3), (5, 3), (8, 0)],
    [(0, 0), (2, -2), (2, 0), (2, 2), (4, -4), (4, 0), (4, 4), (6, -2), (6, 2), (8, 0)],
    [(0, 0), (1, -1), (1, 1), (2, -2), (2, 2), (3, -3), (3, 3), (4, -4), (4, -2), (4, 2), (4, 4), (5, -3), (5, -1), (5, 1), (5, 3), (6, -2), (6, 0), (6, 2), (7, -1), (7, 1), (8, 0)],
    [(0, 0), (5, -3), (5, 3), (6, -2), (6, 2), (7, -1), (7, 1), (8, 0)],
    [(0, 0), (1, -1), (1, 1), (2, 0), (5, -3), (5, 3)],
    [(0, 0), (2, -2), (2, 0), (2, 2), (4, 0), (5, -3), (5, 3), (6, -2), (6, 2)],
    [(0, 0), (1, -1), (1, 1), (2, -2), (2, 2), (3, -3), (3, 3), (4, -2), (4, 2), (5, -3), (5, -1), (5, 1), (5, 3), (6, 0), (7, -1), (7, 1)],
    [(0, 0), (4, -4), (4, 4)],
    [(0, 0), (1, -1), (1, 1), (2, 0), (4, -4), (4, 4), (5, -3), (5, 3)],
    [(0, 0), (2, -2), (2, 0), (2, 2), (4, -4), (4, 0), (4, 4), (6, -2), (6, 2)],
    [(0, 0), (1, -1), (1, 1), (2, -2), (2, 2), (3, -3), (3, 3), (4, -4), (4, -2), (4, 2), (4, 4), (5, -3), (5, -1), (5, 1), (5, 3), (6, -2), (6, 0), (6, 2), (7, -1), (7, 1)],
    [(0, 0), (5, -3), (5, 3), (6, -2), (6, 2), (7, -1), (7, 1)]] : List (List (ℤ × ℤ)))[n]?.getD []).contains (j, y)

private def phase (n : ℕ) : ℕ := if n < 9 then n else 9 + (n - 9) % 8

private def step (f : ℤ → ℤ → Bool) (j y : ℤ) : Bool :=
  Nat.testBit 260 ((f (j-1) y).toNat + 2 *
    ((f (j-2) y).toNat + (f j y).toNat + (f (j-1) (y-1)).toNat + (f (j-1) (y+1)).toNat))

private theorem phase_next (n : ℕ) :
    phase (n+1) = if phase n = 16 then 9 else phase n + 1 := by
  unfold phase
  split <;> split <;> split <;> omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked :
    ∀ (r : Fin 17) (j : Fin 9) (k : Fin 17),
      let y : ℤ := (k.val : ℤ)-8
      (y ≤ (j.val : ℤ) ∧ -y ≤ (j.val : ℤ) ∧ (j.val : ℤ) + y ≤ 8 ∧ (j.val : ℤ) - y ≤ 8) →
      step (tab r.val) j.val y = tab (if r.val = 16 then 9 else r.val+1) j.val y := by
  decide

private theorem shift (n : ℕ) (j y : ℤ) :
    state (n+1) (j-(n+1 : ℕ)) y = step (fun i z => state n (i-n) z) j y := by
  have h0 : j - ((n+1 : ℕ) : ℤ) = j-1-n := by push_cast; ring
  have h1 : j - ((n+1 : ℕ) : ℤ) - 1 = j-2-n := by push_cast; ring
  have h2 : j - ((n+1 : ℕ) : ℤ) + 1 = j-n := by push_cast; ring
  simp only [state, step]
  rw [h1, h2, h0]

private theorem cone (n : ℕ) (j y : ℤ) (h : j < y ∨ j < -y) :
    state n (j-n) y = false := by
  induction n generalizing j y with
  | zero =>
    simp only [Nat.cast_zero, sub_zero, state, decide_eq_false_iff_not]
    omega
  | succ n ih =>
    rw [shift]
    simp only [step]
    rw [ih (j-1) y (by omega), ih (j-2) y (by omega), ih j y h,
      ih (j-1) (y-1) (by omega), ih (j-1) (y+1) (by omega)]
    rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tab_low :
    ∀ (r : Fin 17) (j : Fin 11) (k : Fin 17),
      let x : ℤ := (j.val : ℤ)-2
      let y : ℤ := (k.val : ℤ)-8
      (x < y ∨ x < -y) → tab r.val x y = false := by
  decide

private theorem phase_lt (n : ℕ) : phase n < 17 := by
  unfold phase
  split <;> omega

private theorem edge (n : ℕ) (j y : ℤ) (hp : j + y ≤ 8) (hm : j - y ≤ 8)
    (hj : -2 ≤ j) (hy : -8 ≤ y) (hy' : y ≤ 8) :
    state n (j-n) y = tab (phase n) j y := by
  induction n generalizing j y with
  | zero => simp [phase, tab, state, and_comm]
  | succ n ih =>
    by_cases hl : j < y ∨ j < -y
    · rw [cone (n+1) j y hl]
      have hx : ((j+2).toNat : ℤ) - 2 = j := by omega
      have hz : ((y+8).toNat : ℤ) - 8 = y := by omega
      have hv := tab_low ⟨phase (n+1), phase_lt _⟩ ⟨(j+2).toNat, by omega⟩
        ⟨(y+8).toNat, by omega⟩
      dsimp only at hv
      rw [hx, hz] at hv
      exact (hv hl).symm
    rw [shift, phase_next]
    have hx : (j.toNat : ℤ) = j := by omega
    have hz : ((y+8).toNat : ℤ) - 8 = y := by omega
    have hv := checked ⟨phase n, phase_lt n⟩ ⟨j.toNat, by omega⟩ ⟨(y+8).toNat, by omega⟩
    dsimp only at hv
    rw [hx, hz] at hv
    rw [← hv ⟨by omega, by omega, hp, hm⟩]
    simp only [step]
    rw [ih (j-1) y (by omega) (by omega) (by omega) (by omega) (by omega),
        ih (j-2) y (by omega) (by omega) (by omega) (by omega) (by omega),
        ih j y hp hm hj hy hy',
        ih (j-1) (y-1) (by omega) (by omega) (by omega) (by omega) (by omega),
        ih (j-1) (y+1) (by omega) (by omega) (by omega) (by omega) (by omega)]

private theorem reflect_x (n : ℕ) (x y : ℤ) : state n (-x) y = state n x y := by
  induction n generalizing x y with
  | zero => simp [state]
  | succ n ih =>
    simp only [state, show -x-1 = -(x+1) by ring, show -x+1 = -(x-1) by ring, ih]
    ac_rfl

private theorem reflect_y (n : ℕ) (x y : ℤ) : state n x (-y) = state n x y := by
  induction n generalizing x y with
  | zero => simp [state]
  | succ n ih =>
    simp only [state, show -y-1 = -(y+1) by ring, show -y+1 = -(y-1) by ring, ih]
    ac_rfl

private theorem axis_step (n : ℕ) (x : ℤ)
    (hl : state n (x-1) 0 = false) (hr : state n (x+1) 0 = false) :
    state (n+1) x 0 = false := by
  simp only [state, hl, hr, zero_sub, zero_add, reflect_y]
  cases state n x 0 <;> cases state n x 1 <;> rfl

private theorem edge_zero (n : ℕ) (j : ℤ) (hn : 9 ≤ n) (hj : 7 ≤ j) (hj' : j ≤ 8) :
    state n (j-n) 0 = false := by
  have hc : ∀ r : Fin 8, tab (9+r.val) 7 0 = false ∧ tab (9+r.val) 8 0 = false := by decide
  rw [edge n j 0 (by omega) (by omega) (by omega) (by omega) (by omega),
    phase, if_neg (by omega)]
  have h := hc ⟨(n-9)%8, by omega⟩
  rcases (show j = 7 ∨ j = 8 by omega) with rfl | rfl
  · exact h.1
  · exact h.2

private theorem axis_band (n : ℕ) (x : ℤ) (hn : 9 ≤ n) (hl : 7 ≤ x+n) (hr : 7 ≤ (n : ℤ)-x) :
    state n x 0 = false := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    by_cases hleft : x+(n+1 : ℕ) ≤ 8
    · simpa only [add_sub_cancel_right] using edge_zero (n+1) (x+(n+1 : ℕ)) hn (by omega) hleft
    by_cases hright : ((n+1 : ℕ) : ℤ)-x ≤ 8
    · rw [← reflect_x]
      simpa only [add_sub_cancel_right] using edge_zero (n+1) (-x+(n+1 : ℕ)) hn (by omega) (by omega)
    apply axis_step
    by_cases h : 9 ≤ n
    · exact ih (x-1) h (by omega) (by omega)
    · have hx : x = 0 := by omega
      have ht : state 8 (-1) 0 = false := by
        exact (edge 8 7 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by decide)
      obtain rfl : n = 8 := by omega
      simpa [hx] using ht
    by_cases h : 9 ≤ n
    · exact ih (x+1) h (by omega) (by omega)
    · have hx : x = 0 := by omega
      have ht : state 8 (-1) 0 = false := by
        exact (edge 8 7 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by decide)
      obtain rfl : n = 8 := by omega
      simpa [hx, reflect_x] using ht

private def b (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (min (n+1) 9), ((tab (phase n) j 0).toNat : ℤ) * 10^(n-j)

private theorem a_eq (n : ℕ) : a n = b n := by
  unfold a b
  rw [← Finset.sum_subset (s₁ := Finset.range (min (n+1) 9)) (s₂ := Finset.range (n+1))]
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [edge n j 0 (by omega) (by omega) (by omega) (by omega) (by omega)]
  · intro j hj
    simp only [Finset.mem_range] at *
    omega
  · intro j hj hn
    simp only [Finset.mem_range] at *
    rw [axis_band n (j-n) (by omega) (by omega) (by omega)]
    simp

private theorem axis_period (n : ℕ) (hn : 12 < n) (j : Fin 9) :
    tab (phase n) j.val 0 = tab (phase (n-4)) j.val 0 := by
  have hc : ∀ (r : Fin 8) (k : Fin 9),
      tab (9+(r.val+4)%8) k.val 0 = tab (9+r.val) k.val 0 := by decide
  rw [phase, phase, if_neg (by omega), if_neg (by omega)]
  have hh : (n-9)%8 = ((n-4-9)%8+4)%8 := by omega
  rw [hh]
  exact hc ⟨(n-4-9)%8, by omega⟩ j

private theorem rec (n : ℕ) (hn : 12 < n) : a n = 10000 * a (n-4) := by
  rw [a_eq, a_eq]
  unfold b
  rw [min_eq_right (by omega), min_eq_right (by omega), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hh := Finset.mem_range.mp hj
  rw [axis_period n hn ⟨j, hh⟩, show n-j = (n-4-j)+4 by omega, pow_add]
  ring

private def num (n : ℕ) : ℤ :=
  (if n=0 then 1 else 0) + (if n=1 then 10 else 0) + (if n=2 then 101 else 0) +
  (if n=3 then 1000 else 0) + (if n=5 then 1000 else 0) + (if n=6 then 100 else 0) +
  (if n=7 then 10 else 0) + (if n=8 then 1 else 0) - (if n=12 then 10000 else 0)

private theorem coeff_scalar (k d n : ℕ) :
    coeff n ((k : PowerSeries ℤ)*X^d) = if n=d then (k : ℤ) else 0 := by
  rw [← map_natCast (C : ℤ →+* PowerSeries ℤ), coeff_C_mul_X_pow]

private theorem series_eq :
    mk a * ((1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2)) =
      (1 + 10 * X + 101 * X ^ 2 + 1000 * X ^ 3 + 1000 * X ^ 5 + 100 * X ^ 6 + 10 * X ^ 7 + X ^ 8
       - 10000 * X ^ 12 : PowerSeries ℤ) := by
  rw [show ((1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2) : PowerSeries ℤ) =
    1 - 10000 * X ^ 4 by ring]
  apply PowerSeries.ext
  intro n
  have lin := coeff_scalar 10 1 n
  simp only [pow_one] at lin
  have sc : (10000 : PowerSeries ℤ) = C (10000 : ℤ) := by
    exact (map_natCast (C : ℤ →+* PowerSeries ℤ) 10000).symm
  have hmul : mk a * (10000 * X^4) = (mk a * X^4) * C (10000 : ℤ) := by rw [← sc]; ring
  simp only [mul_sub, mul_one, hmul, map_sub, map_add]
  rw [show coeff n (10 * X : PowerSeries ℤ) = (if n=1 then 10 else 0) from lin,
    show coeff n (101 * X^2 : PowerSeries ℤ) = (if n=2 then 101 else 0) from coeff_scalar 101 2 n,
    show coeff n (1000 * X^3 : PowerSeries ℤ) = (if n=3 then 1000 else 0) from coeff_scalar 1000 3 n,
    show coeff n (1000 * X^5 : PowerSeries ℤ) = (if n=5 then 1000 else 0) from coeff_scalar 1000 5 n,
    show coeff n (100 * X^6 : PowerSeries ℤ) = (if n=6 then 100 else 0) from coeff_scalar 100 6 n,
    show coeff n (10 * X^7 : PowerSeries ℤ) = (if n=7 then 10 else 0) from coeff_scalar 10 7 n,
    show coeff n (10000 * X^12 : PowerSeries ℤ) = (if n=12 then 10000 else 0) from coeff_scalar 10000 12 n]
  simp only [coeff_mul_C, coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X_pow]
  change a n - (if 4 ≤ n then a (n-4) else 0) * 10000 = num n
  by_cases h : 12 < n
  · rw [rec n h, if_pos (by omega)]
    have hz : num n = 0 := by
      unfold num
      split_ifs <;> omega
    rw [hz]
    ring
  · have hc : ∀ k : Fin 13,
        b k.val - (if 4 ≤ k.val then b (k.val-4) else 0) * 10000 = num k.val := by decide
    simpa only [a_eq] using hc ⟨n, by omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a280371_c2.main :=
  ⟨rec, series_eq⟩
