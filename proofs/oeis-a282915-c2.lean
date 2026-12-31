import OMAStatements.S_oeis_a282915_c2

open OMA.S_oeis_a282915_c2

private def rule (c l r d u : Bool) : Bool :=
  Nat.testBit 529 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

private def phase (n : ℕ) : ℕ := if n < 8 then n else 8 + n % 4

private def front (r : ℕ) (k y : ℤ) : Bool :=
  if r = 0 then decide (k = 0 ∧ y = 0) else if k < 0 then true else
    Nat.testBit ((([[256, 0, 0, 0, 0, 0, 0],
      [130815, 130175, 130815, 131071, 131071, 131071, 131071],
      [130815, 130175, 129343, 130175, 130815, 131071, 131071],
      [130815, 130175, 129727, 127007, 129727, 130175, 130815],
      [130815, 130175, 129343, 127263, 124879, 127263, 129343],
      [130815, 130175, 129727, 128095, 125615, 114951, 125615],
      [130815, 130175, 129343, 127263, 123151, 114695, 105587],
      [130815, 130175, 129727, 128095, 126063, 121975, 107147],
      [130815, 130175, 129343, 127263, 123791, 114951, 99203],
      [130815, 130175, 129727, 128095, 126703, 121143, 113787],
      [130815, 130175, 129343, 127263, 123151, 114695, 98947],
      [130815, 130175, 129727, 128095, 126063, 121975, 113787]] : List (List ℕ))[r]?.getD [])[k.toNat]?.getD 0) (y+8).toNat

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem front_step (r : Fin 12) (k : Fin 7) (j : Fin 13) :
    let y : ℤ := ((j : ℕ) : ℤ) - 6
    let k : ℤ := (k : ℕ)
    k - 6 ≤ y → y ≤ 6 - k →
    front (if (r : ℕ) = 11 then 8 else (r : ℕ) + 1) k y =
      rule (front r (k-1) y) (front r k y) (front r (k-2) y)
        (front r (k-1) (y-1)) (front r (k-1) (y+1)) := by
  revert r k j
  decide

private theorem phase_bound (n : ℕ) : phase n < 12 := by
  unfold phase
  split <;> omega

private theorem phase_succ (n : ℕ) :
    phase (n+1) = if phase n = 11 then 8 else phase n + 1 := by
  unfold phase
  split <;> split <;> split <;> omega

private theorem phase_pos (n : ℕ) (h : 0 < n) : phase n ≠ 0 := by
  unfold phase
  split <;> omega

private theorem outer (n : ℕ) (x y : ℤ) (h : (n : ℤ) < x) :
    state n x y = (n != 0) := by
  induction n generalizing x y with
  | zero => simp [state, show x ≠ 0 by omega]
  | succ n ih =>
    simp only [state, step]
    rw [ih x y (by omega), ih (x-1) y (by omega), ih (x+1) y (by omega),
      ih x (y-1) (by omega), ih x (y+1) (by omega)]
    cases n <;> simp <;> decide

private theorem strip (n : ℕ) (x y : ℤ)
    (hl : (n : ℤ) - x - 6 ≤ y) (hu : y ≤ 6 - ((n : ℤ) - x)) :
    state n x y = front (phase n) ((n : ℤ)-x) y := by
  induction n generalizing x y with
  | zero =>
    simp [state, phase, front, show -x = 0 ↔ x = 0 by omega]
  | succ n ih =>
    by_cases hx : (n : ℤ) + 1 < x
    · rw [outer (n+1) x y (by omega)]
      simp [front, phase_pos (n+1) (by omega), hx]
    let k : Fin 7 := ⟨((n : ℤ)+1-x).toNat, by omega⟩
    let j : Fin 13 := ⟨(y+6).toNat, by omega⟩
    have hk : ((k : ℕ) : ℤ) = (n : ℤ)+1-x := by dsimp [k]; omega
    have hj : ((j : ℕ) : ℤ) - 6 = y := by dsimp [j]; omega
    have he := front_step ⟨phase n, phase_bound n⟩ k j
    dsimp only at he
    rw [hk, hj, ← phase_succ] at he
    change rule (state n x y) (state n (x-1) y) (state n (x+1) y)
      (state n x (y-1)) (state n x (y+1)) = _
    rw [ih x y (by omega) (by omega), ih (x-1) y (by omega) (by omega),
      ih (x+1) y (by omega) (by omega), ih x (y-1) (by omega) (by omega),
      ih x (y+1) (by omega) (by omega)]
    convert (he (by omega) (by omega)).symm using 2 <;> push_cast <;> ring

private theorem reflect_x (n : ℕ) (x y : ℤ) : state n (-x) y = state n x y := by
  induction n generalizing x y with
  | zero => simp [state]
  | succ n ih =>
    simp only [state, step, show -x - 1 = -(x+1) by ring, show -x + 1 = -(x-1) by ring,
      ih, add_comm ((state n (x+1) y).toNat) ((state n (x-1) y).toNat)]

private theorem reflect_y (n : ℕ) (x y : ℤ) : state n x (-y) = state n x y := by
  induction n generalizing x y with
  | zero => simp [state]
  | succ n ih =>
    simp only [state, step, show -y - 1 = -(y+1) by ring, show -y + 1 = -(y-1) by ring, ih]
    congr 1
    ac_rfl

private theorem axis_step (n : ℕ) (x : ℤ) :
    state (n+1) x 0 = rule (state n x 0) (state n (x-1) 0) (state n (x+1) 0)
      (state n x 1) (state n x 1) := by
  change rule _ _ _ (state n x (0-1)) (state n x (0+1)) = _
  rw [show (0 : ℤ)-1 = -1 by decide, reflect_y]
  rfl

private def tail (n : ℕ) (x : ℤ) : Bool :=
  decide (x % 4 = if n % 2 = 0 then 2 else 0)

private theorem tail_neg (n : ℕ) (x : ℤ) : tail n (-x) = tail n x := by
  apply Bool.eq_iff_iff.mpr
  simp only [tail, decide_eq_true_eq]
  split <;> omega

private theorem tail_step (n : ℕ) (x : ℤ) (v : Bool) :
    rule (tail n x) (tail n (x-1)) (tail n (x+1)) v v = tail (n+1) x := by
  have hl : (x-1)%4 = (x%4+3)%4 := by omega
  have hr : (x+1)%4 = (x%4+1)%4 := by omega
  have hn : (n+1)%2 = (n%2+1)%2 := by omega
  unfold tail
  rw [hl, hr, hn]
  have hk : 0 ≤ x % 4 := Int.emod_nonneg _ (by decide)
  have hm : x % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  have hq : n % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases x % 4 <;> interval_cases n % 2 <;> cases v <;> decide

private theorem sixth (n : ℕ) (hn : 7 ≤ n) :
    front (phase n) 6 0 = tail n ((n : ℤ)-6) := by
  have hx : ((n : ℤ)-6)%4 = ((n%4 : ℕ) + 2 : ℤ)%4 := by omega
  have hp : n%2 = n%4%2 := by omega
  by_cases h : n = 7
  · subst n
    decide
  have hb : n % 4 < 4 := Nat.mod_lt _ (by decide)
  simp only [phase, if_neg (show ¬ n < 8 by omega), tail, hx, hp]
  interval_cases n % 4 <;> decide

private theorem seventh (n : ℕ) (hn : 7 ≤ n) (v : Bool) :
    rule (front (phase n) 6 0) (tail n ((n : ℤ)-7)) (front (phase n) 5 0) v v =
      tail (n+1) ((n : ℤ)-6) := by
  have hl : ((n : ℤ)-7)%4 = ((n%4 : ℕ) + 1 : ℤ)%4 := by omega
  have hr : ((n : ℤ)-6)%4 = ((n%4 : ℕ) + 2 : ℤ)%4 := by omega
  have hp : n%2 = n%4%2 := by omega
  have hq : (n+1)%2 = (n%4+1)%2 := by omega
  by_cases h : n = 7
  · subst n
    cases v <;> decide
  have hb : n % 4 < 4 := Nat.mod_lt _ (by decide)
  simp only [phase, if_neg (show ¬ n < 8 by omega), tail, hl, hr, hp, hq]
  interval_cases n % 4 <;> cases v <;> decide

private theorem tail_eq (n : ℕ) (x : ℤ) (hn : 7 ≤ n) (hx : 0 ≤ x)
    (hk : 6 ≤ (n : ℤ)-x) : state n x 0 = tail n x := by
  by_cases h6 : (n : ℤ)-x = 6
  · rw [strip n x 0 (by omega) (by omega), h6, sixth n hn, show (n : ℤ)-6 = x by omega]
  cases n with
  | zero => omega
  | succ n =>
    rw [axis_step]
    by_cases h7 : n = 6
    · subst h7
      have h : x = 0 := by omega
      subst x
      rw [show (0 : ℤ)-1 = -1 by decide, reflect_x, show (0 : ℤ)+1 = 1 by decide,
        strip 6 0 0 (by omega) (by omega), strip 6 1 0 (by omega) (by omega)]
      cases state 6 0 1 <;> decide
    have hn' : 7 ≤ n := by omega
    have prev (z : ℤ) (hz : |z| ≤ (n : ℤ)-6) : state n z 0 = tail n z := by
      by_cases hp : 0 ≤ z
      · exact tail_eq n z hn' hp (by rw [abs_of_nonneg hp] at hz; omega)
      · rw [← reflect_x n z 0, ← tail_neg n z]
        exact tail_eq n (-z) hn' (by omega) (by rw [abs_of_neg (by omega : z < 0)] at hz; omega)
    by_cases h7' : (n : ℤ)+1-x = 7
    · rw [strip n x 0 (by omega) (by omega), prev (x-1) (by rw [abs_le]; omega),
        strip n (x+1) 0 (by omega) (by omega)]
      rw [show (n : ℤ)-x = 6 by omega, show (n : ℤ)-(x+1) = 5 by omega,
        show x-1 = (n : ℤ)-7 by omega]
      simpa only [show (n : ℤ)-6 = x by omega] using seventh n hn' (state n x 1)
    · rw [prev x (by rw [abs_le]; omega), prev (x-1) (by rw [abs_le]; omega),
        prev (x+1) (by rw [abs_le]; omega), tail_step]
termination_by n

private def digit (n i : ℕ) : Bool :=
  if i ≤ 6 then front (phase n) i 0 else tail n ((n : ℤ)-i)

private def value (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n+1), (digit n i).toNat * 10^(n-i)

private theorem value_eq (n : ℕ) : a n = value n := by
  unfold a value
  apply Finset.sum_congr rfl
  intro i hi
  have hr := Finset.mem_range.mp hi
  rw [show (i : ℤ)-n = -((n : ℤ)-i) by ring, reflect_x]
  unfold digit
  split
  · rw [strip n ((n : ℤ)-i) 0 (by omega) (by omega), sub_sub_cancel]
  · rw [tail_eq n ((n : ℤ)-i) (by omega) (by omega) (by omega)]

private def ending (n : ℕ) : ℕ := if n % 2 = 0 then 100 else 1

private theorem append (n : ℕ) (hn : 8 ≤ n) :
    a (n+4) = a n * 10000 + ending n := by
  rw [value_eq, value_eq n]
  unfold value
  have hsplit : n+4+1 = n+1+4 := by omega
  rw [hsplit, Finset.sum_range_add, Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hr := Finset.mem_range.mp hi
    have hd : digit (n+4) i = digit n i := by
      unfold digit
      split
      · have hp : phase (n+4) = phase n := by unfold phase; split <;> split <;> omega
        rw [hp]
      · have he : ((n+4 : ℕ) : ℤ) - i = (n : ℤ) - i + 4 := by push_cast; ring
        rw [he]
        simp only [tail, show (((n : ℤ)-i)+4)%4 = ((n : ℤ)-i)%4 by omega,
          show (n+4)%2 = n%2 by omega]
    rw [hd, show n+4-i = n-i+4 by omega, pow_add, ← mul_assoc]
    rfl
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [digit, if_neg (show ¬ (n+1+0 ≤ 6) by omega),
      if_neg (show ¬ (n+1+1 ≤ 6) by omega), if_neg (show ¬ (n+1+2 ≤ 6) by omega),
      if_neg (show ¬ (n+1+3 ≤ 6) by omega), tail, ending]
    push_cast
    have hb : n % 2 < 2 := Nat.mod_lt _ (by decide)
    have hp : (n+4)%2 = n%2 := by omega
    rw [hp]
    have h0 : (n : ℤ)+4-((n : ℤ)+1+0) = 3 := by ring
    have h1 : (n : ℤ)+4-((n : ℤ)+1+1) = 2 := by ring
    have h2 : (n : ℤ)+4-((n : ℤ)+1+2) = 1 := by ring
    have h3 : (n : ℤ)+4-((n : ℤ)+1+3) = 0 := by ring
    simp only [h0, h1, h2, h3, show n+3-n = 3 by omega,
      show n+2-n = 2 by omega, show n+1-n = 1 by omega, Nat.sub_self,
      show n+4-(n+1+0) = 3 by omega, show n+4-(n+1+1) = 2 by omega,
      show n+4-(n+1+2) = 1 by omega, show n+4-(n+1+3) = 0 by omega]
    interval_cases n % 2 <;> decide

private theorem recur (n : ℕ) (hn : 10 < n) :
    (a n : ℤ) = a (n-2) + 10000 * a (n-4) - 10000 * a (n-6) := by
  by_cases h : n < 14
  · interval_cases n <;> simp only [value_eq] <;> decide
  have h1 := append (n-4) (by omega)
  have h2 := append (n-6) (by omega)
  rw [show n-4+4 = n by omega] at h1
  rw [show n-6+4 = n-2 by omega] at h2
  have he : ending (n-4) = ending (n-6) := by
    simp only [ending, show (n-4)%2 = (n-6)%2 by omega]
  rw [he] at h1
  omega

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a282915_c2.main := by
  constructor
  · exact recur
  · let A : PowerSeries ℤ := PowerSeries.mk fun n => (a n : ℤ)
    change A * _ = _
    have hd : ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) *
        (1 + 100 * X ^ 2) : PowerSeries ℤ) =
        1 - C 1 * X^2 - C 10000 * X^4 + C 10000 * X^6 := by
      simp only [map_one, map_ofNat]
      ring
    rw [hd, ← map_ofNat (C : ℤ →+* PowerSeries ℤ) 9890, ← map_ofNat (C : ℤ →+* PowerSeries ℤ) 10989,
      ← map_ofNat (C : ℤ →+* PowerSeries ℤ) 1000]
    have hc (n k : ℕ) (c : ℤ) :
        coeff n (A * (C c * X^k)) =
          if k ≤ n then (a (n-k) : ℤ) * c else 0 := by
      rw [← mul_assoc, coeff_mul_X_pow']
      split
      · rw [coeff_mul_C, coeff_mk]
      · rfl
    have hp (n k : ℕ) (c : ℤ) :
        coeff n (C c * X^k) = c * (if n = k then 1 else 0) := by
      rw [coeff_C_mul, coeff_X_pow]
    have ha (n : ℕ) : coeff n A = a n := coeff_mk _ _
    apply PowerSeries.ext
    intro n
    rw [mul_add, mul_sub, mul_sub, mul_one]
    simp only [map_add, map_sub, hc, hp, coeff_X, coeff_one, ha, mul_one, coeff_X_pow]
    by_cases hn : 10 < n
    · simp only [if_pos (show 2 ≤ n by omega), if_pos (show 4 ≤ n by omega),
        if_pos (show 6 ≤ n by omega), if_neg (show n ≠ 0 by omega),
        if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 5 by omega),
        if_neg (show n ≠ 6 by omega), if_neg (show n ≠ 10 by omega)]
      rw [recur n hn]
      ring
    · interval_cases n <;> simp only [value_eq] <;> decide
