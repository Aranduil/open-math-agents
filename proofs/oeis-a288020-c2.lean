import OMAStatements.S_oeis_a288020_c2

open OMA.S_oeis_a288020_c2

private def around (s : ℤ → ℤ → Bool) (x y : ℤ) : ℕ :=
  (s (x - 1) y).toNat + (s (x + 1) y).toNat +
    (s x (y - 1)).toNat + (s x (y + 1)).toNat

private theorem rule (s : ℤ → ℤ → Bool) (x y : ℤ) :
    step s x y = (!s x y || decide (around s x y = 2 ∨ around s x y = 3)) := by
  unfold step around
  cases s x y <;> cases s (x - 1) y <;> cases s (x + 1) y <;>
    cases s x (y - 1) <;> cases s x (y + 1) <;> decide

private def diamond (k : ℤ) (x y : ℤ) : Bool :=
  decide (|x| + |y| ≤ k)

private def axis (k : ℤ) (x y : ℤ) : Bool :=
  decide ((|x| = 0 ∨ |y| = 0) ∧ |x| + |y| ≤ k)

private def cross (k : ℤ) (x y : ℤ) : Bool :=
  decide (((|x| = 0 ∨ |y| = 0) ∧ |x| + |y| ≤ k) ∨ (|x| = 1 ∧ |y| = 1))

private def band (k : ℤ) (x y : ℤ) : Bool :=
  decide ((|x| ≤ 1 ∨ |y| ≤ 1) ∧ |x| + |y| ≤ k)

private theorem bit (p : Prop) [Decidable p] :
    decide p = if p then true else false := by
  by_cases h : p <;> simp [h]

private theorem countBit (p : Prop) [Decidable p] :
    (decide p).toNat = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

private theorem countNegBit (p : Prop) [Decidable p] :
    (!decide p).toNat = if p then 0 else 1 := by
  by_cases h : p <;> simp [h]

set_option maxHeartbeats 8000000 in
private theorem moves :
    step (diamond 0) = (fun x y => !diamond 0 x y) ∧
    step (fun x y => !diamond 0 x y) = diamond 1 ∧
    step (diamond 1) = (fun x y => !diamond 1 x y) ∧
    step (fun x y => !diamond 1 x y) = diamond 2 ∧
    step (diamond 2) = (fun x y => !axis 2 x y) ∧
    step (fun x y => !axis 2 x y) = diamond 3 ∧
    step (diamond 3) = (fun x y => !cross 3 x y) ∧
    (∀ k : ℤ, 3 ≤ k → step (fun x y => !cross k x y) = band (k + 1)) ∧
    (∀ k : ℤ, 4 ≤ k → step (band k) = (fun x y => !cross k x y)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try intro k hk
    funext x y
    rw [rule, Bool.eq_iff_iff]
    rcases lt_trichotomy x 0 with hx | rfl | hx <;>
      rcases lt_trichotomy y 0 with hy | rfl | hy <;>
      simp (disch := omega) only [around, diamond, axis, band, cross, abs_of_nonneg,
        abs_of_nonpos, Bool.or_eq_true_iff, Bool.not_eq_true_eq_eq_false,
        Bool.not_not, decide_eq_true_eq, decide_eq_false_iff_not, countBit, countNegBit] <;>
      (try split_ifs) <;> constructor <;> intro h <;> first | omega | (norm_num at * <;> omega)

private theorem initial : state 0 = diamond 0 := by
  funext x y
  simp [state, diamond, show |x| + |y| ≤ 0 ↔ x = 0 ∧ y = 0 by
    constructor
    · have hx := abs_nonneg x
      have hy := abs_nonneg y
      intro h
      exact ⟨abs_eq_zero.mp (by omega), abs_eq_zero.mp (by omega)⟩
    · rintro ⟨rfl, rfl⟩
      simp]

private theorem early :
    state 1 = (fun x y => !diamond 0 x y) ∧
    state 2 = diamond 1 ∧
    state 3 = (fun x y => !diamond 1 x y) ∧
    state 4 = diamond 2 ∧
    state 5 = (fun x y => !axis 2 x y) ∧
    state 6 = diamond 3 ∧
    state 7 = (fun x y => !cross 3 x y) := by
  rcases moves with ⟨h1, h2, h3, h4, h5, h6, h7, _, _⟩
  have e1 : state 1 = _ := (congrArg step initial).trans h1
  have e2 : state 2 = _ := (congrArg step e1).trans h2
  have e3 : state 3 = _ := (congrArg step e2).trans h3
  have e4 : state 4 = _ := (congrArg step e3).trans h4
  have e5 : state 5 = _ := (congrArg step e4).trans h5
  have e6 : state 6 = _ := (congrArg step e5).trans h6
  have e7 : state 7 = _ := (congrArg step e6).trans h7
  exact ⟨e1, e2, e3, e4, e5, e6, e7⟩

private theorem stages (k : ℕ) :
    state (2 * k + 7) = (fun x y => !cross ((k : ℤ) + 3) x y) ∧
    state (2 * k + 8) = band ((k : ℤ) + 4) := by
  rcases moves with ⟨_, _, _, _, _, _, _, he, ho⟩
  induction k with
  | zero =>
    have h := early.2.2.2.2.2.2
    exact ⟨h, (congrArg step h).trans (he 3 (by omega))⟩
  | succ k ih =>
    have h : state ((2 * k + 8) + 1) = (fun x y => !cross ((k : ℤ) + 4) x y) :=
      (congrArg step ih.2).trans (ho _ (by omega))
    have h' : state (((2 * k + 8) + 1) + 1) = band (((k : ℤ) + 4) + 1) :=
      (congrArg step h).trans (he _ (by omega))
    constructor
    · rw [show 2 * (k + 1) + 7 = (2 * k + 8) + 1 by omega, h]
      simp only [Nat.cast_succ]
      rw [show (k : ℤ) + 1 + 3 = (k : ℤ) + 4 by omega]
    · rw [show 2 * (k + 1) + 8 = ((2 * k + 8) + 1) + 1 by omega, h']
      simp only [Nat.cast_succ]
      rw [show (k : ℤ) + 1 + 4 = (k : ℤ) + 4 + 1 by omega]

private theorem reflected (n : ℕ) :
    a n = ∑ j ∈ Finset.range (n + 1), (state n (-(j : ℤ)) (-(j : ℤ))).toNat * 10 ^ j := by
  rw [a, ← Finset.sum_range_reflect
    (fun j => (state n (-(j : ℤ)) (-(j : ℤ))).toNat * 10 ^ j)]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [show n + 1 - 1 - i = n - i by omega,
    show (i : ℤ) - n = -((n - i : ℕ) : ℤ) by omega]

private theorem evenDigit {n : ℕ} (hn : 5 < n) (hp : n % 2 = 0) (j : ℕ) :
    state n (-(j : ℤ)) (-(j : ℤ)) = decide (j ≤ 1) := by
  by_cases h : n = 6
  · rw [h, early.2.2.2.2.2.1]
    simp only [diamond, abs_neg, abs_of_nonneg (Int.natCast_nonneg _), bit]
    split_ifs <;> first | rfl | omega
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 2 * k + 8 := ⟨(n - 8) / 2, by omega⟩
    rw [(stages k).2]
    simp only [band, abs_neg, abs_of_nonneg (Int.natCast_nonneg _), bit]
    split_ifs <;> first | rfl | omega

private theorem oddDigit {n : ℕ} (hn : 5 < n) (hp : n % 2 = 1) (j : ℕ) :
    state n (-(j : ℤ)) (-(j : ℤ)) = decide (2 ≤ j) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 2 * k + 7 := ⟨(n - 7) / 2, by omega⟩
  rw [(stages k).1]
  simp only [cross, abs_neg, abs_of_nonneg (Int.natCast_nonneg _), bit]
  split_ifs <;> first | rfl | omega

private theorem low (n : ℕ) (hn : 1 ≤ n) :
    (∑ j ∈ Finset.range (n + 1), if j ≤ 1 then 10 ^ j else 0) = (11 : ℕ) := by
  calc
    _ = ∑ j ∈ Finset.range 2, (if j ≤ 1 then 10 ^ j else 0) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j hj hj'
      simp only [Finset.mem_range] at hj'
      exact if_neg (by omega)
    _ = 11 := by decide

private theorem evenValue (n : ℕ) (hn : 5 < n) (hp : n % 2 = 0) : a n = 11 := by
  rw [reflected, ← low n (by omega)]
  apply Finset.sum_congr rfl
  intro j _
  rw [evenDigit hn hp, bit]
  split_ifs <;> simp

private theorem geom (n : ℕ) :
    9 * (∑ j ∈ Finset.range n, (10 : ℤ) ^ j) = 10 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

private theorem oddScaled (n : ℕ) (hn : 5 < n) (hp : n % 2 = 1) :
    9 * (a n : ℤ) = 10 ^ (n + 1) - 100 := by
  have h : a n + 11 = ∑ j ∈ Finset.range (n + 1), 10 ^ j := by
    rw [reflected, ← low n (by omega), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [oddDigit hn hp, bit]
    split_ifs <;> simp_all <;> omega
  have hz := congrArg (fun z : ℕ => (z : ℤ)) h
  push_cast at hz
  have hg := geom (n + 1)
  linarith

private theorem recurrence (n : ℕ) (hn : 9 < n) :
    (a n : ℤ) = 101 * a (n - 2) - 100 * a (n - 4) := by
  by_cases hp : n % 2 = 0
  · rw [evenValue n (by omega) hp,
      evenValue (n - 2) (by omega) (by omega), evenValue (n - 4) (by omega) (by omega)]
    norm_num
  · have h0 := oddScaled n (by omega) (by omega)
    have h2 := oddScaled (n - 2) (by omega) (by omega)
    have h4 := oddScaled (n - 4) (by omega) (by omega)
    rw [show n + 1 = (n - 4 + 1) + 4 by omega, pow_add] at h0
    rw [show n - 2 + 1 = (n - 4 + 1) + 2 by omega, pow_add] at h2
    norm_num at h0 h2
    linarith

private theorem samples :
    a 0 = 1 ∧ a 1 = 10 ∧ a 2 = 1 ∧ a 3 = 1110 ∧ a 4 = 11 ∧
    a 5 = 111110 ∧ a 6 = 11 ∧ a 7 = 11111100 ∧ a 8 = 11 ∧ a 9 = 1111111100 := by
  rcases early with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have h8 : state 8 = band 4 := (stages 0).2
  have h9 : state 9 = (fun x y => !cross 4 x y) := (stages 1).1
  simp only [a, initial, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  decide

open PowerSeries

private theorem generating :
    mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) =
      1 + 10 * X - 100 * X ^ 2 + 100 * X ^ 3 + 10 * X ^ 4 - 1000 * X ^ 6 - 10 * X ^ 7 +
      1000 * X ^ 9 := by
  have hd : ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) : PowerSeries ℤ) =
      1 - 101 * X ^ 2 + 100 * X ^ 4 := by ring
  rw [hd, ← map_ofNat (C (R := ℤ)) 101, ← map_ofNat (C (R := ℤ)) 100,
    ← map_ofNat (C (R := ℤ)) 10, ← map_ofNat (C (R := ℤ)) 1000]
  apply PowerSeries.ext
  intro n
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub,
    coeff_mul_X_pow', coeff_mul_C, coeff_C_mul_X_pow, coeff_C_mul, coeff_mk, coeff_one, coeff_X, coeff_C]
  by_cases hn : 9 < n
  · rw [if_pos (show 2 ≤ n by omega), if_pos (show 4 ≤ n by omega)]
    simp (disch := omega) only [if_neg, if_pos, mul_zero, add_zero, sub_zero, Nat.cast_ofNat]
    have h := recurrence n hn
    linarith
  · rcases samples with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    interval_cases n <;> norm_num [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

theorem OMA.solution : type_of% @OMA.S_oeis_a288020_c2.main := by
  refine ⟨generating, evenValue, ?_, recurrence⟩
  intro n hn hp
  have h := oddScaled n hn hp
  rw [pow_succ] at h
  omega
