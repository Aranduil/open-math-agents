import OMAStatements.S_oeis_a280608_c2

open OMA.S_oeis_a280608_c2

private theorem outside (n : ℕ) (x y : ℤ) (h : (n : ℤ) < x+y ∨ (n : ℤ) < x-y) :
    state n x y = false := by
  induction n generalizing x y with
  | zero =>
    simp only [state, decide_eq_false_iff_not]
    omega
  | succ n ih =>
    simp only [state, step]
    rw [ih x y (by omega), ih (x-1) y (by omega), ih (x+1) y (by omega),
      ih x (y-1) (by omega), ih x (y+1) (by omega)]
    decide

private theorem flipX (n : ℕ) (x y : ℤ) : state n (-x) y = state n x y := by
  induction n generalizing x y with
  | zero => simp [state]
  | succ n ih =>
    simp only [state, step, show -x-1 = -(x+1) by omega, show -x+1 = -(x-1) by omega, ih]
    apply congrArg (Nat.testBit 294)
    omega

private theorem flipY (n : ℕ) (x y : ℤ) : state n x (-y) = state n x y := by
  induction n generalizing x y with
  | zero => simp [state]
  | succ n ih =>
    simp only [state, step, show -y-1 = -(y+1) by omega, show -y+1 = -(y-1) by omega, ih]
    apply congrArg (Nat.testBit 294)
    omega

private theorem swapXY (n : ℕ) (x y : ℤ) : state n y x = state n x y := by
  induction n generalizing x y with
  | zero => simp [state, and_comm]
  | succ n ih =>
    simp only [state, step]
    rw [ih x y, ih x (y-1), ih x (y+1), ih (x-1) y, ih (x+1) y]
    apply congrArg (Nat.testBit 294)
    omega

private def tip (r : ℕ) (d y : ℤ) : Bool :=
  if 0 ≤ d ∧ -d ≤ y ∧ y ≤ d then
    decide (d = 0 ∨ (d = 1 ∧ r % 2 = 1) ∨
      (d = 2 ∧ (y = 0 ∧ r % 2 = 1 ∨ (y = 2 ∨ y = -2) ∧ 2 ≤ r)) ∨
      (d = 3 ∧ ((y = 1 ∨ y = -1) ∧ r ≠ 2 ∨ (y.natAbs = 2 ∨ y.natAbs = 3) ∧ r = 3)))
  else false

private theorem tipState (n : ℕ) (hn : 4 ≤ n) (d y : ℤ) (hd : d ≤ 3) :
    state n ((n : ℤ)-d) y = tip (n % 4) d y := by
  induction n, hn using Nat.le_induction generalizing d y with
  | base =>
    by_cases h : 0 ≤ d ∧ -d ≤ y ∧ y ≤ d
    · rcases h with ⟨h0, h1, h2⟩
      interval_cases d <;> interval_cases y <;> decide
    · rw [outside _ _ _ (by omega)]
      simp [tip, h]
  | succ n hn ih =>
    by_cases h : 0 ≤ d ∧ -d ≤ y ∧ y ≤ d
    · simp only [state, step, Nat.cast_succ]
      rw [show (n : ℤ)+1-d = n-(d-1) by omega,
        show (n : ℤ)-(d-1)-1 = n-d by omega,
        show (n : ℤ)-(d-1)+1 = n-(d-2) by omega,
        ih (d-1) y (by omega), ih d y hd, ih (d-2) y (by omega),
        ih (d-1) (y-1) (by omega), ih (d-1) (y+1) (by omega)]
      have hr : n % 4 < 4 := by omega
      rw [show (n+1)%4 = (n%4+1)%4 by omega]
      generalize n%4 = r at *
      rcases h with ⟨h0, h1, h2⟩
      interval_cases d <;> interval_cases y <;> interval_cases r <;> decide
    · rw [outside _ _ _ (by omega)]
      simp [tip, h]

private theorem tip3 (n : ℕ) (hn : 4 ≤ n) :
    state n ((n : ℤ)-3) 0 = false ∧
    state n ((n : ℤ)-3) 1 = decide (n%4 ≠ 2) ∧
    state n ((n : ℤ)-2) 0 = decide (n%4%2 = 1) := by
  rw [tipState n hn 3 0 (by decide), tipState n hn 3 1 (by decide), tipState n hn 2 0 (by decide)]
  simp [tip]

private theorem middle (n : ℕ) (hn : 5 ≤ n) :
    state n 0 0 = true ∧ state n 1 0 = false ∧ state n 1 1 = true ∧
      ∀ x : ℤ, 2 ≤ x → x ≤ (n : ℤ)-3 → state n x 0 = false := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro x hx hx'
    interval_cases x <;> decide
  | succ n hn ih =>
    obtain ⟨h0, h1, hd, hi⟩ := ih
    have h2 := hi 2 (by omega) (by omega)
    have changeY (x : ℤ) : state n x (0-1) = state n x (0+1) := flipY n x 1
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [state, step, show (0:ℤ)-1 = -1 by decide, show (0:ℤ)+1 = 1 by decide,
        flipX, flipY, swapXY n 1 0, h0, h1]
      decide
    · simp only [state, step, show (1:ℤ)-1 = 0 by decide, show (1:ℤ)+1 = 2 by decide,
        changeY, show (0:ℤ)+1 = 1 by decide, h0, h1, h2, hd]
      decide
    · simp only [state, step, show (1:ℤ)-1 = 0 by decide, show (1:ℤ)+1 = 2 by decide,
        swapXY n 1 0, swapXY n 1 2, h1, hd]
      cases state n 1 2 <;> decide
    · intro x hx hx'
      by_cases ha : x = (n : ℤ)-2
      · subst x
        convert (tip3 (n+1) (by omega)).1 using 2 <;> omega
      have hc := hi x hx (by omega)
      have hl : state n (x-1) 0 = false := by
        by_cases he : x-1 = 1
        · rwa [he]
        · exact hi _ (by omega) (by omega)
      simp only [state, step, changeY, show (0:ℤ)+1 = 1 by decide, hc, hl]
      by_cases hb : x = (n : ℤ)-3
      · subst x
        rw [show (n : ℤ)-3+1 = n-2 by omega, (tip3 n (by omega)).2.2, (tip3 n (by omega)).2.1]
        have hr : n%4 < 4 := by omega
        generalize n%4 = r at *
        interval_cases r <;> decide
      · rw [hi (x+1) (by omega) (by omega)]
        cases state n x 1 <;> decide

private theorem aValue (n : ℕ) (hn : 5 ≤ n) :
    a n = 2^n + n%2 * 2^(n-1) + n%2 * 2^(n-2) + 1 := by
  unfold a
  rw [Finset.sum_congr rfl (g := fun i =>
    (if i = 0 then 2^n else 0) + (if i = 1 then n%2 * 2^(n-1) else 0) +
    (if i = 2 then n%2 * 2^(n-2) else 0) + (if i = n then 1 else 0))]
  · have h0 : 0 ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
    have h1 : 1 ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
    have h2 : 2 ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
    simp [Finset.sum_add_distrib, h0, h1, h2]
  · intro i hi
    have hin : i ≤ n := by simpa using hi
    rw [show (i : ℤ)-n = -((n : ℤ)-i) by omega, flipX]
    by_cases h : i ≤ 2
    · have hn4 : 4 ≤ n := by omega
      rw [tipState n hn4 i 0 (by omega)]
      have hp : n%2 < 2 := by omega
      have hm : n%4%2 = n%2 := by omega
      interval_cases i <;> simp [tip, hm, show 0 ≠ n by omega, show 1 ≠ n by omega, show 2 ≠ n by omega]
      all_goals generalize n%2 = r at *
      all_goals interval_cases r <;> simp
    · obtain ⟨h0, h1, _, hm⟩ := middle n hn
      by_cases he : i = n
      · subst i
        simpa [h0, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega]
      by_cases hf : i+1 = n
      · rw [show (n : ℤ)-i = 1 by omega, h1]
        simp [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega, he]
      · rw [hm _ (by omega) (by omega)]
        simp [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega, he]

private theorem scaled (n : ℕ) (hn : 4 ≤ n) :
    8 * (a n : ℤ) = 8 - 3 * (-2 : ℤ)^n + 11 * 2^n := by
  by_cases h4 : n = 4
  · subst n
    decide
  have hn5 : 5 ≤ n := by omega
  rw [aValue n hn5]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [show (-2 : ℤ) = (-1) * 2 by decide, mul_pow, neg_one_pow_eq_pow_mod_two]
  have h1 : (2 : ℤ)^n = 2 * 2^(n-1) := by
    conv_lhs => rw [show n = (n-1)+1 by omega, pow_succ]
    ring
  have h2 : (2 : ℤ)^n = 4 * 2^(n-2) := by
    conv_lhs => rw [show n = (n-2)+2 by omega, pow_add]
    ring
  have hp : n%2 < 2 := by omega
  generalize n%2 = r at *
  interval_cases r <;> norm_num <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a280608_c2.main := by
  constructor
  · intro n hn
    have h := scaled n (by omega)
    omega
  · intro n hn
    have h := scaled n (by omega)
    have h1 := scaled (n-1) (by omega)
    have h2 := scaled (n-2) (by omega)
    have h3 := scaled (n-3) (by omega)
    rw [show n = (n-3)+3 by omega, pow_add, pow_add] at h
    rw [show n-1 = (n-3)+2 by omega, pow_add, pow_add] at h1
    rw [show n-2 = (n-3)+1 by omega, pow_add, pow_add] at h2
    norm_num at h h1 h2
    rw [show n-3+3 = n by omega] at h
    rw [show n-3+2 = n-1 by omega] at h1
    rw [show n-3+1 = n-2 by omega] at h2
    omega
