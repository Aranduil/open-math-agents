import OMAStatements.S_oeis_a282916_c2

open OMA.S_oeis_a282916_c2 PowerSeries


private theorem outside (n : ℕ) (hn : 0 < n) (x y : ℤ)
    (h : (n : ℤ) < x + y ∨ (n : ℤ) < x - y) : state n x y = true := by
  induction n generalizing x y with
  | zero => omega
  | succ n ih =>
    by_cases hn' : n = 0
    · subst n
      have h₀ : ¬ (x = 0 ∧ y = 0) := by omega
      have h₁ : ¬ (x - 1 = 0 ∧ y = 0) := by omega
      have h₂ : ¬ (x + 1 = 0 ∧ y = 0) := by omega
      have h₃ : ¬ (x = 0 ∧ y - 1 = 0) := by omega
      have h₄ : ¬ (x = 0 ∧ y + 1 = 0) := by omega
      simp [state, step, h₀, h₁, h₂, h₃, h₄]
    · rw [state, step, ih (by omega) x y (by omega),
        ih (by omega) (x - 1) y (by omega), ih (by omega) (x + 1) y (by omega),
        ih (by omega) x (y - 1) (by omega), ih (by omega) x (y + 1) (by omega)]
      rfl

private def edge (k : ℕ) (d y : ℤ) : Bool :=
  if d < 0 ∨ y < -d ∨ d < y then true else
  !(Nat.testBit
    (if d = 0 then 32 else if d = 1 then 112 else
      if d = 2 then (if k % 2 = 0 then 216 else 168) else
      if d = 3 then (if k % 2 = 0 then 476 else 372) else
      if d = 4 then (if k = 0 then 910 else if k = 1 then 546 else if k = 2 then 990 else 626) else
        (if k = 0 then 2015 else if k = 1 then 1241 else if k = 2 then 2047 else 1137))
    (y + 5).toNat)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem edgeStep (k : ℕ) (hk : k < 4) (d y : ℤ) (hd : d ≤ 5)
    (hi : ¬ (d < 0 ∨ y < -d ∨ d < y)) :
    step (fun x z => edge k (d - 1 - x) z) 0 y = edge ((k + 1) % 4) d y := by
  have hd₀ : 0 ≤ d := by omega
  have hyl : -5 ≤ y := by omega
  have hyu : y ≤ 5 := by omega
  interval_cases k <;> interval_cases d <;> interval_cases y <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem edgeState (n : ℕ) (hn : 6 ≤ n) (d y : ℤ) (hd : d ≤ 5) :
    state n ((n : ℤ) - d) y = edge (n % 4) d y := by
  induction n generalizing d y with
  | zero => omega
  | succ n ih =>
    by_cases ho : d < 0 ∨ y < -d ∨ d < y
    · rw [outside _ (by omega) _ _ (by omega)]
      simp [edge, ho]
    by_cases h₆ : n = 5
    · subst n
      have hd₀ : 0 ≤ d := by omega
      have hyl : -5 ≤ y := by omega
      have hyu : y ≤ 5 := by omega
      interval_cases d <;> interval_cases y <;> decide
    have hₙ : 6 ≤ n := by omega
    have hmod : (n + 1) % 4 = (n % 4 + 1) % 4 := by omega
    rw [hmod, ← edgeStep (n % 4) (by omega) d y hd ho, state, step, step]
    norm_num only [add_zero, sub_zero, zero_add, Nat.cast_succ]
    rw [show (n : ℤ) + 1 - d = n - (d - 1) by ring,
        show (n : ℤ) - (d - 1) - 1 = n - d by ring,
        show (n : ℤ) - (d - 1) + 1 = n - (d - 2) by ring]
    simp only [ih hₙ _ _ (show d - 1 ≤ 5 by omega), ih hₙ _ _ hd,
      ih hₙ _ _ (show d - 2 ≤ 5 by omega), show d - 1 - -1 = d by ring,
      show d - 1 - 1 = d - 2 by ring, zero_sub]

private theorem reflectX (n : ℕ) (x y : ℤ) : state n (-x) y = state n x y := by
  induction n generalizing x y with
  | zero => simp [state]
  | succ n ih =>
    simp only [state, step]
    rw [show -x - 1 = -(x + 1) by ring,
      show -x + 1 = -(x - 1) by ring]
    simp only [ih]
    congr 1 <;> omega

private theorem reflectY (n : ℕ) (x y : ℤ) : state n x (-y) = state n x y := by
  induction n generalizing x y with
  | zero => simp [state]
  | succ n ih =>
    simp only [state, step]
    rw [show -y - 1 = -(y + 1) by ring,
      show -y + 1 = -(y - 1) by ring]
    simp only [ih]
    congr 1 <;> omega

private def axisBit (k : ℕ) (d : ℤ) : Bool :=
  decide (d % 4 = ((k % 4 : ℕ) : ℤ) + (if k % 2 = 0 then 2 else 0) ∨
    d % 4 = ((k % 4 : ℕ) : ℤ) + (if k % 2 = 0 then 2 else 0) - 4)

private def row (k : ℕ) (d : ℤ) : Bool :=
  if d ≤ 5 then edge (k % 4) d 0 else axisBit k d

private def evolve (c l r v : Bool) : Bool :=
  Nat.testBit 529 (c.toNat + 2 * (l.toNat + r.toNat + v.toNat + v.toNat))

private theorem innerStep (k : ℕ) (d : ℤ) (v : Bool) :
    evolve (axisBit k (d - 1)) (axisBit k d) (axisBit k (d - 2)) v = axisBit (k + 1) d := by
  generalize hk : k % 4 = j
  generalize hd : d % 4 = r
  have hj : j < 4 := by omega
  have hr₀ : 0 ≤ r := by omega
  have hr₄ : r < 4 := by omega
  unfold axisBit
  rw [hk, show (k + 1) % 4 = (j + 1) % 4 by omega,
    show k % 2 = j % 2 by omega, show (k + 1) % 2 = (j + 1) % 2 by omega,
    hd, show (d - 1) % 4 = (r - 1) % 4 by omega,
    show (d - 2) % 4 = (r - 2) % 4 by omega]
  interval_cases j <;> interval_cases r <;> cases v <;> decide

private theorem rowStep (k : ℕ) (d : ℤ) (hd : 6 ≤ d) (v : Bool)
    (hv : d = 6 → v = edge (k % 4) 5 1) :
    evolve (row k (d - 1)) (row k d) (row k (d - 2)) v = row (k + 1) d := by
  by_cases hh : 8 ≤ d
  · simpa [row, show ¬ d - 1 ≤ 5 by omega, show ¬ d ≤ 5 by omega,
      show ¬ d - 2 ≤ 5 by omega] using innerStep k d v
  have h₁ : k % 4 < 4 := by omega
  generalize hj : k % 4 = j at *
  have hj' : (k + 1) % 4 = (j + 1) % 4 := by omega
  have hp : k % 2 = j % 2 := by omega
  have hp' : (k + 1) % 2 = (j + 1) % 2 := by omega
  interval_cases d <;> interval_cases j <;> cases v <;>
    simp_all [row, axisBit, edge, evolve, Nat.testBit]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem axisState (n : ℕ) (hn : 6 ≤ n) (d : ℤ) (hd : d ≤ n) :
    state n ((n : ℤ) - d) 0 = row n d := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    by_cases hsmall : d ≤ 5
    · simpa [row, hsmall] using edgeState (n + 1) hn d 0 hsmall
    by_cases hbase : n < 8
    · have : 5 ≤ n := by omega
      have : 6 ≤ d := by omega
      have : d ≤ 8 := by omega
      interval_cases n <;> interval_cases d <;> first | omega | decide
    have hn' : 6 ≤ n := by omega
    have hc : (n : ℤ) + 1 - d = n - (d - 1) := by ring
    have hr : (n : ℤ) + 1 - d + 1 = n - (d - 2) := by ring
    have hl : state n ((n : ℤ) + 1 - d - 1) 0 = row n d := by
      rw [show (n : ℤ) + 1 - d - 1 = n - d by ring]
      by_cases h : d ≤ (n : ℤ)
      · exact ih hn' d h
      have he : d = (n : ℤ) + 1 := by omega
      rw [show (n : ℤ) - d = -(1 : ℤ) by omega, reflectX,
        show (1 : ℤ) = n - (d - 2) by omega, ih hn' (d - 2) (by omega)]
      have ho : (d - 2) % 4 ≠ ((n % 4 : ℕ) : ℤ) + (if n % 2 = 0 then 2 else 0) := by
        split <;> omega
      have ho' : d % 4 ≠ ((n % 4 : ℕ) : ℤ) + (if n % 2 = 0 then 2 else 0) := by
        split <;> omega
      have hpo : (d - 2) % 4 ≠ ((n % 4 : ℕ) : ℤ) + (if n % 2 = 0 then 2 else 0) - 4 := by
        split <;> omega
      have hpo' : d % 4 ≠ ((n % 4 : ℕ) : ℤ) + (if n % 2 = 0 then 2 else 0) - 4 := by
        split <;> omega
      simp only [row, axisBit, if_neg (show ¬ d - 2 ≤ 5 by omega), if_neg hsmall, ho, ho', hpo, hpo', or_self]
    rw [state, step, Nat.cast_succ, hl, hr, hc, ih hn' (d - 1) (by omega),
      ih hn' (d - 2) (by omega), zero_add, show (0 : ℤ) - 1 = -1 by rfl, reflectY]
    apply rowStep n d (by omega)
    intro hv
    rw [hv]
    exact edgeState n hn' 5 1 (by omega)

private theorem axisBit_eq (n : ℕ) (x : ℤ) :
    axisBit n ((n : ℤ) - x) = decide (x % 4 = if n % 2 = 0 then 2 else 0) := by
  unfold axisBit
  apply Bool.decide_congr
  split <;> omega

private theorem digit (n i : ℕ) (hn : 6 ≤ n) :
    state n i 0 = row n ((n : ℤ) - i) := by
  simpa using axisState n hn ((n : ℤ) - i) (by omega)

private theorem shift (n : ℕ) (hn : 6 ≤ n) :
    a (n + 4) = a n + 10 ^ (n + (if n % 2 = 0 then 2 else 4)) := by
  let j : ℕ := if n % 2 = 0 then 2 else 0
  have hj : j < 4 := by dsimp [j]; split <;> omega
  have hpre : (∑ i ∈ Finset.range 4, (state (n + 4) i 0).toNat * 10 ^ (n + 4 - i)) =
      10 ^ (n + 4 - j) := by
    rw [Finset.sum_eq_single j]
    · rw [digit _ _ (by omega), row, if_neg (by omega), axisBit_eq]
      simp [j, show (n + 4) % 2 = n % 2 by omega]
      split <;> simp_all
    · intro i hi hij
      have hi' := Finset.mem_range.mp hi
      rw [digit _ _ (by omega), row, if_neg (by omega), axisBit_eq]
      have h : (i : ℤ) % 4 ≠ (if (n + 4) % 2 = 0 then 2 else 0) := by
        dsimp [j] at hij
        split at hij <;> split <;> omega
      simp [h]
    · simp [hj]
  have hshift (i : ℕ) : state (n + 4) ((4 + i : ℕ) : ℤ) 0 = state n i 0 := by
    rw [digit _ _ (by omega), digit _ _ hn]
    push_cast
    rw [show (n : ℤ) + 4 - (4 + i) = n - i by ring]
    simp [row, axisBit, show (n + 4) % 4 = n % 4 by omega,
      show (n + 4) % 2 = n % 2 by omega]
  unfold a
  rw [show n + 4 + 1 = 4 + (n + 1) by omega, Finset.sum_range_add, hpre]
  simp_rw [hshift, show ∀ i : ℕ, n + 4 - (4 + i) = n - i by intro i; omega]
  rw [show n + 4 - j = n + (if n % 2 = 0 then 2 else 4) by dsimp [j]; split <;> omega]
  exact add_comm _ _

private def initial (n : ℕ) : ℕ :=
  [1, 0, 100, 0, 11100, 100000, 11100, 10000000, 1111100, 1000100000,
    100011100, 100010000000][n]!

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem initial_eq (n : ℕ) (hn : n ≤ 11) : a n = initial n := by
  by_cases h : n < 6
  · interval_cases n <;> decide
  unfold a
  simp_rw [digit n _ (by omega : 6 ≤ n)]
  interval_cases n <;> decide

private theorem recur (n : ℕ) (hn : 10 < n) :
    (a n : ℤ) = 100 * a (n - 2) + a (n - 4) - 100 * a (n - 6) := by
  by_cases h : n = 11
  · subst n
    norm_num [initial_eq 11 (by decide), initial_eq 9 (by decide),
      initial_eq 7 (by decide), initial_eq 5 (by decide), initial]
  have h₁ := shift (n - 4) (by omega)
  have h₂ := shift (n - 6) (by omega)
  rw [show n - 4 + 4 = n by omega] at h₁
  rw [show n - 6 + 4 = n - 2 by omega,
    show (n - 6) % 2 = (n - 4) % 2 by omega] at h₂
  rw [show n - 4 + (if (n - 4) % 2 = 0 then 2 else 4) =
    (n - 6 + (if (n - 4) % 2 = 0 then 2 else 4)) + 2 by omega, pow_add] at h₁
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a282916_c2.main := by
  refine ⟨recur, ?_⟩
  let A := mk (fun n => (a n : ℤ))
  change A * _ = _
  have hD : A * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + X ^ 2)) =
      A - (A * X ^ 2) * C 100 - A * X ^ 4 + (A * X ^ 6) * C 100 := by
    simp <;> ring
  rw [hD]
  have hc (b : ℤ) (k n : ℕ) : coeff n (C b * X ^ k) = b * (if n = k then 1 else 0) := by
    rw [coeff_C_mul, coeff_X_pow]
  have hr : (1 : PowerSeries ℤ) + 1099 * X ^ 4 + 100000 * X ^ 5 - 1098900 * X ^ 6 - 10000000 * X ^ 10 =
      1 + C 1099 * X ^ 4 + C 100000 * X ^ 5 - C 1098900 * X ^ 6 - C 10000000 * X ^ 10 := by simp
  rw [hr]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', A, coeff_mk, hc, coeff_one]
  by_cases hn : 10 < n
  · simp [show 2 ≤ n by omega, show 4 ≤ n by omega, show 6 ≤ n by omega,
      show n ≠ 0 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega,
      show n ≠ 6 by omega, show n ≠ 10 by omega]
    linarith [recur n hn]
  have h (i : ℕ) (hi : i ≤ n) := initial_eq i (by omega : i ≤ 11)
  interval_cases n <;> norm_num [h, initial]
