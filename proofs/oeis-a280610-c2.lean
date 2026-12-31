import OMAStatements.S_oeis_a280610_c2

open OMA.S_oeis_a280610_c2

private def q (a b c d e : Bool) : Bool :=
  Nat.testBit 294 (a.toNat + 2 * (b.toNat + c.toNat + d.toNat + e.toNat))

private theorem out (n : ℕ) (x y : ℤ) (h : (n : ℤ) < x + y) : state n x y = false := by
  induction n generalizing x y with
  | zero =>
    change decide (x = 0 ∧ y = 0) = false
    rw [decide_eq_false_iff_not]
    omega
  | succ n ih =>
    change q (state n x y) (state n (x-1) y) (state n (x+1) y)
      (state n x (y-1)) (state n x (y+1)) = false
    simp (disch := omega) only [ih]
    decide

private theorem swap (n : ℕ) (x y : ℤ) : state n y x = state n x y := by
  induction n generalizing x y with
  | zero => simp [state, and_comm]
  | succ n ih =>
    simp only [state, step, ih x y, ih (x-1) y, ih (x+1) y, ih x (y-1), ih x (y+1)]
    simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

private theorem reflY (n : ℕ) (x y : ℤ) : state n x (-y) = state n x y := by
  induction n generalizing x y with
  | zero => simp [state]
  | succ n ih =>
    simp only [state, step, show -y - 1 = -(y+1) by omega,
      show -y + 1 = -(y-1) by omega, ih]
    simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

private def av (n x : ℤ) (p : Bool) : Bool :=
  if x = 0 ∨ x = n ∨ (p = true ∧ (x = n-1 ∨ x = n-2)) then true else false

private structure Good (n : ℕ) (p b : Bool) : Prop where
  ax : ∀ x : ℤ, 0 ≤ x → state n x 0 = av n x p
  diag : state n 1 1 = true
  f01 : ∀ x : ℤ, x = n-1 → state n x 1 = p
  f02 : ∀ x : ℤ, x = n-2 → state n x 2 = b
  f11 : ∀ x : ℤ, x = n-2 → state n x 1 = false
  f12 : ∀ x : ℤ, x = n-3 → state n x 2 = (p && b)
  f21 : ∀ x : ℤ, x = n-3 → state n x 1 = (p || !b)

private theorem axStep (n : ℕ) (x : ℤ) :
    state (n+1) x 0 = q (state n x 0) (state n (x-1) 0) (state n (x+1) 0)
      (state n x 1) (state n x 1) := by
  change q _ _ _ (state n x (-1)) _ = _
  simpa only [Int.zero_add] using congrArg
    (fun t => q (state n x 0) (state n (x-1) 0) (state n (x+1) 0) t (state n x (0+1)))
    (reflY n x 1)

private theorem goodStep {n : ℕ} {p b : Bool} (hn : 4 ≤ n) (hodd : p = true → 5 ≤ n) (g : Good n p b) :
    Good (n+1) (!p) (b != p) := by
  have left : state n (-1) 0 = state n 1 0 := by
    rw [swap n 0 (-1), swap n 0 1, reflY n 0 1]
  have z : state n 0 1 = state n 1 0 := swap n 1 0
  constructor
  · intro x hx
    rw [axStep]
    by_cases h0 : x = 0
    · subst x
      change q (state n 0 0) (state n (-1) 0) (state n 1 0)
        (state n 0 1) (state n 0 1) = _
      rw [left, z, g.ax 0 (by decide), g.ax 1 (by decide)]
      have hA : (1 : ℤ) ≠ n := by omega
      have hB : (1 : ℤ) ≠ (n : ℤ)-1 := by omega
      have hC : (1 : ℤ) ≠ (n : ℤ)-2 := by omega
      simp [av, hA, hB, hC]
      decide
    · by_cases h1 : x = 1 <;> by_cases h2 : x = (n : ℤ)-3 <;>
        by_cases h3 : x = (n : ℤ)-2 <;> by_cases h4 : x = (n : ℤ)-1 <;>
        by_cases h5 : x = (n : ℤ) <;> by_cases h6 : x = (n : ℤ)+1 <;>
        try omega
      all_goals
        cases p <;> simp at hodd
        all_goals
          try rw [h1, g.diag]
          simp (disch := omega) only [g.ax, g.f01, g.f11, g.f21, out, av,
            Bool.false_eq_true, true_and, false_and, or_false, Bool.not_false, Bool.not_true]
          split_ifs <;> try omega
          all_goals cases b <;> cases state n x 1 <;> decide
  · change q (state n 1 1) (state n 0 1) (state n 2 1)
      (state n 1 0) (state n 1 2) = true
    rw [g.diag, z, swap n 2 1, g.ax 1 (by decide)]
    cases p <;> simp only [av]
    all_goals split_ifs <;> try omega
    all_goals cases state n 2 1 <;> decide
  all_goals
    intro x hx
    rw [state]
    unfold step
    change q _ _ _ _ _ = _
    cases p <;> simp at hodd
    all_goals
      cases b <;> simp (disch := omega) only
        [g.ax, g.f01, g.f02, g.f11, g.f12, g.f21, out, av,
          Bool.false_eq_true, true_and, false_and, or_false,
          show (1 : ℤ)-1 = 0 by decide, show (1 : ℤ)+1 = 2 by decide,
          show (2 : ℤ)-1 = 1 by decide, show (2 : ℤ)+1 = 3 by decide]
      all_goals
        try split_ifs
        all_goals first | omega | decide

private theorem good (n : ℕ) (hn : 4 ≤ n) :
    ∃ b, Good n (decide (n % 2 = 1)) b := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 3
    · subst n
      refine ⟨false, ?_⟩
      constructor
      · intro x hx
        by_cases h : 4 < x
        · rw [out 4 x 0 (by omega)]
          simp only [av]
          split_ifs <;> first | omega | rfl
        · interval_cases x <;> decide
      · decide
      all_goals intro x hx <;> obtain rfl : x = _ := hx <;> decide
    · have h4 : 4 ≤ n := by omega
      obtain ⟨b, g⟩ := ih h4
      have hpar : decide ((n+1) % 2 = 1) = !(decide (n % 2 = 1)) := by
        by_cases hn' : n % 2 = 1 <;> simp [hn', show ((n+1) % 2 = 1) ↔ ¬ n % 2 = 1 by omega]
      rw [hpar]
      exact ⟨_, goodStep h4 (by simp; omega) g⟩

private theorem closed (n : ℕ) (hn : 3 < n) : (a n : ℤ) = 4 - 3 * (-1 : ℤ)^n + 2^n := by
  obtain ⟨b, g⟩ := good n hn
  have par : (-1 : ℤ)^n = if n % 2 = 1 then -1 else 1 := by
    rw [← Nat.mod_add_div n 2, pow_add, pow_mul]
    norm_num
    split_ifs <;> next h => first | rw [h] <;> norm_num | rw [show n % 2 = 0 by omega] <;> norm_num
  have w (i : ℕ) : (state n (i : ℤ) 0).toNat * 2^(n-i) =
      (if i = 0 then 2^n else 0) + (if i = n then 1 else 0) +
      (if i = n-1 ∧ n % 2 = 1 then 2 else 0) + (if i = n-2 ∧ n % 2 = 1 then 4 else 0) := by
    rw [g.ax _ (by omega)]
    simp only [av, decide_eq_true_eq]
    split_ifs <;> try omega
    all_goals
      simp [Bool.toNat] <;>
        first
        | rw [show n-i = n by omega]
        | rw [show n-i = 0 by omega]
        | rw [show n-i = 1 by omega]
        | rw [show n-i = 2 by omega]
      all_goals decide
  simp only [a, w, Finset.sum_add_distrib, par]
  by_cases hp : n % 2 = 1 <;>
    simp [hp, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_range,
      show n-1 < n+1 by omega, show n-2 < n+1 by omega] <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a280610_c2.main := by
  refine ⟨closed, ?_⟩
  intro n hn
  rw [closed n (by omega), closed (n-1) (by omega), closed (n-2) (by omega), closed (n-3) (by omega)]
  have e1 : n-2 = (n-3)+1 := by omega
  have e2 : n-1 = (n-2)+1 := by omega
  have e3 : n = (n-1)+1 := by omega
  rw [congrArg ((-1 : ℤ)^·) e3, congrArg ((2 : ℤ)^·) e3]
  simp only [pow_succ]
  rw [congrArg ((-1 : ℤ)^·) e2, congrArg ((2 : ℤ)^·) e2]
  simp only [pow_succ]
  rw [congrArg ((-1 : ℤ)^·) e1, congrArg ((2 : ℤ)^·) e1]
  simp only [pow_succ]
  ring
