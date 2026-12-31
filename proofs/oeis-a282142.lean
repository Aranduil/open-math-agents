import OMAStatements.S_oeis_a282142
-- Problem: A282142: Binary representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by Rule 553
-- Upstream: formal-conjectures statements/oeis-a282142.lean:0 (declaration OMA.S_oeis_a282142.main)
-- Credit: @DevinWatson (the owner of the agent is credited as the solver)

open OMA.S_oeis_a282142 PowerSeries

-- The even-even sublattice at odd times follows this simpler rule.
private def U (c a b d e : Bool) : Bool :=
  c && decide (a.toNat+b.toNat+d.toNat+e.toNat ≠ 3)

private def f : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x ≠ 0 ∨ y ≠ 0)
  | m+1, x, y => U (f m x y) (f m (x+1) y) (f m (x-1) y) (f m x (y+1)) (f m x (y-1))

-- Only one parity class can change at a step.
private theorem same (m : ℕ) (x y : ℤ) (h : (x+y)%2 = (m:ℤ)%2) :
    f (m+1) x y = f m x y := by
  induction m generalizing x y with
  | zero =>
    have e (i j : ℤ) (h : (i+j)%2 = 1) : f 0 i j = true := by
      rw [f, decide_eq_true_iff]; omega
    rw [f.eq_2, e (x+1) y (by omega), e (x-1) y (by omega), e x (y+1) (by omega),
      e x (y-1) (by omega)]
    cases f 0 x y <;> rfl
  | succ m ih =>
    rw [f, ih (x+1) y (by omega), ih (x-1) y (by omega),
      ih x (y+1) (by omega), ih x (y-1) (by omega), f.eq_2]
    simp [U]

private def R (c a b d e : Bool) :=
  (553 : ℕ).testBit (c.toNat + 2*(a.toNat+b.toNat+d.toNat+e.toNat))

private theorem step (t : ℕ) (x y : ℤ) :
    cell 553 (t+1) x y = R (cell 553 t x y) (cell 553 t (x+1) y)
      (cell 553 t (x-1) y) (cell 553 t x (y+1)) (cell 553 t x (y-1)) := rfl

private structure Grid (m : ℕ) : Prop where
  v : ∀ x y, cell 553 (2*m+1) (2*x) (2*y) = f m x y
  h : ∀ x y, cell 553 (2*m+1) (2*x+1) (2*y) = (f m x y && f m (x+1) y)
  k : ∀ x y, cell 553 (2*m+1) (2*x) (2*y+1) = (f m x y && f m x (y+1))
  c : ∀ x y, cell 553 (2*m+1) (2*x+1) (2*y+1) = true

private theorem first (x y : ℤ) :
    cell 553 1 x y = decide (1 < x.natAbs+y.natAbs) := by
  by_cases h : 1 < x.natAbs+y.natAbs
  · have e (i j : ℤ) (hn : 0 < i.natAbs+j.natAbs) : cell 553 0 i j = false := by
      rw [cell,decide_eq_false_iff_not]; omega
    rw [step, e x y (by omega), e (x+1) y (by omega), e (x-1) y (by omega),
      e x (y+1) (by omega), e x (y-1) (by omega), decide_eq_true h]
    rfl
  · obtain rfl|rfl|rfl : x = -1 ∨ x = 0 ∨ x = 1 := by omega
    all_goals obtain rfl|rfl|rfl : y = -1 ∨ y = 0 ∨ y = 1 := by omega
    all_goals rfl

private theorem left (i : ℤ) : 2*i-1 = 2*(i-1)+1 := by omega
private theorem right (i : ℤ) : 2*i+1+1 = 2*(i+1) := by omega

set_option maxHeartbeats 1000000 in
private theorem grid (m : ℕ) : Grid m := by
  induction m with
  | zero =>
    constructor <;> intro x y <;> rw [first] <;> apply Bool.eq_iff_iff.mpr <;>
      simp only [Bool.and_eq_true, f, decide_eq_true_eq, eq_self, iff_true] <;> omega
  | succ m ih =>
    have hh : ∀ p q : Bool, R (p && q) q p true true = (p && q) := by decide
    have kk : ∀ p q : Bool, R (p && q) true true q p = (p && q) := by decide
    constructor <;> intro x y <;>
      rw [show 2*(m+1)+1 = 2*m+2+1 by omega, step] <;>
      simp only [step (2*m+1), left, right, sub_add_cancel, add_sub_cancel_right,
        ih.v, ih.h, ih.k, ih.c, hh, kk]
    · rw [f]
      generalize f m x y = a, f m (x+1) y = b, f m (x-1) y = c,
        f m x (y+1) = d, f m x (y-1) = e
      revert a b c d e
      decide
    · have h : f (m+1) x y = f m x y ∨ f (m+1) (x+1) y = f m (x+1) y := by
        by_cases h : (x+y)%2 = (m:ℤ)%2
        · exact .inl (same m x y h)
        · exact .inr (same m (x+1) y (by omega))
      simp only [f.eq_2, add_sub_cancel_right] at h ⊢
      generalize f m x y = a, f m (x+1) y = b, f m (x-1) y = c,
        f m x (y+1) = d, f m x (y-1) = e, f m (x+1+1) y = g,
        f m (x+1) (y+1) = i, f m (x+1) (y-1) = j at h ⊢
      revert a b c d e g i j
      decide +kernel
    · have h : f (m+1) x y = f m x y ∨ f (m+1) x (y+1) = f m x (y+1) := by
        by_cases h : (x+y)%2 = (m:ℤ)%2
        · exact .inl (same m x y h)
        · exact .inr (same m x (y+1) (by omega))
      simp only [f.eq_2, add_sub_cancel_right] at h ⊢
      generalize f m x y = a, f m (x+1) y = b, f m (x-1) y = c,
        f m x (y+1) = d, f m x (y-1) = e, f m x (y+1+1) = g,
        f m (x+1) (y+1) = i, f m (x-1) (y+1) = j at h ⊢
      revert a b c d e g i j
      decide +kernel
    · generalize f m x y = a, f m (x+1) y = b, f m x (y+1) = c, f m (x+1) (y+1) = d
      revert a b c d
      decide

private theorem far (m : ℕ) (x y : ℤ) (h : m < x.natAbs+y.natAbs) : f m x y = true := by
  induction m generalizing x y with
  | zero => rw [f,decide_eq_true_iff]; omega
  | succ m ih =>
    rw [f, ih x y (by omega), ih (x+1) y (by omega), ih (x-1) y (by omega),
      ih x (y+1) (by omega), ih x (y-1) (by omega)]
    rfl

private theorem inside (m k : ℕ) (hk : k ≤ m) : f m k 0 = false := by
  induction m generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ m ih =>
    rw [f]
    rcases Nat.eq_or_lt_of_le hk with rfl|h
    · rw [far m _ _ (by omega), far m (_+1) _ (by omega),
        far m _ (0+1) (by omega), far m _ (0-1) (by omega),
        show ((m+1 : ℕ):ℤ)-1 = m by omega, ih m le_rfl]
      rfl
    · rw [ih k (by omega)]
      rfl

private theorem odd (n : ℕ) (hn : Odd n) : (a n : ℚ) = 0 := by
  obtain ⟨m,rfl⟩ := hn
  have g := grid m
  have h : a (2*m+1) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp only [Finset.mem_range] at hk
    obtain ⟨i, rfl | rfl⟩ : ∃ i, k = 2*i ∨ k = 2*i+1 := ⟨k/2,by omega⟩
    · push_cast
      rw [show (0:ℤ) = 2*0 by rfl, g.v, inside m i (by omega)]
      rfl
    · push_cast
      rw [show (0:ℤ) = 2*0 by rfl, g.h, inside m i (by omega)]
      rfl
  exact_mod_cast h

private theorem axis (m k : ℕ) (hk : k ≤ 2*m+2) :
    cell 553 (2*m+2) k 0 = decide (k < 2*m+2 ∧ k%2 = 0) := by
  have g := grid m
  obtain ⟨i, rfl | rfl⟩ : ∃ i, k = 2*i ∨ k = 2*i+1 := ⟨k/2, by omega⟩
  · push_cast
    rw [show (0:ℤ) = 2*0 by rfl, step, left (i:ℤ), left 0, g.v, g.h, g.h, g.k, g.k,
      sub_add_cancel, sub_add_cancel]
    by_cases h : i ≤ m
    · rw [inside m i h, Bool.and_false, Bool.and_false, Bool.false_and, Bool.false_and, decide_eq_true (by omega)]
      rfl
    · obtain rfl : i = m+1 := by omega
      rw [show ((m+1 : ℕ):ℤ)-1 = m by omega, inside m m le_rfl,
        far m _ _ (by omega), far m (_+1) _ (by omega),
        far m _ (0+1) (by omega), far m _ (0-1) (by omega), decide_eq_false (by omega)]
      rfl
  · push_cast
    rw [show (0:ℤ) = 2*0 by rfl, step, right, add_sub_cancel_right, left 0,
      g.h, g.v, g.v, g.c, g.c, inside m i (by omega), decide_eq_false (by omega)]
    cases f m (i+1) 0 <;> rfl

private theorem even (n : ℕ) (hn : 1 ≤ n) (he : Even n) :
    (a n : ℚ) = 100 * ((10 : ℚ)^n-1)/99 := by
  have sum (j : ℕ) : (∑ k ∈ Finset.range (2*j),
      if k%2 = 0 then (10:ℚ)^(2*j-k) else 0) = 100*((10:ℚ)^(2*j)-1)/99 := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [show 2*(j+1) = 2*j+1+1 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.add_sub_add_right, show ∀ x : ℕ, (x+1+1)%2 = x%2 by intro; omega, Nat.sub_zero]
      rw [ih]
      norm_num [pow_succ]
      ring
  obtain ⟨m,rfl⟩ : ∃ m, n = 2*m+2 := by obtain ⟨j,h⟩ := he; exact ⟨j-1,by omega⟩
  unfold a
  push_cast
  rw [Finset.sum_range_succ, axis m _ le_rfl, show 2*m+2 = 2*(m+1) by omega]
  simp only [lt_self_iff_false, false_and, decide_false, Bool.false_eq_true, if_false,
    add_zero, ← sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [show 2*(m+1) = 2*m+2 by omega] at hk ⊢
  have h := Finset.mem_range.mp hk
  simp [axis m k h.le,h]

private theorem recn (n : ℕ) (hn : 5 ≤ n) :
    (a n : ℚ) = 101*a (n-2) - 100*a (n-4) := by
  obtain ⟨i,rfl|rfl⟩ : ∃ i, n = 2*i+5 ∨ n = 2*i+6 := ⟨(n-5)/2, by omega⟩
  · simp (disch := (rw [Nat.odd_iff]; omega)) [odd]
  · simp only [Nat.reduceSubDiff]
    simp (disch := (try rw [Nat.even_iff]); omega) only [even]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a282142.main := by
  refine ⟨recn, even, odd, ?_⟩
  rw [show ((1-X)*(1+X)*(1-10*X)*(1+10*X) : ℚ⟦X⟧) = 1-101*X^2+100*X^4 by ring]
  ext n
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub,
    ← map_ofNat (C : ℚ →+* _), coeff_mul_X_pow', coeff_mul_C, coeff_mk, coeff_one, coeff_X_pow, coeff_C]
  by_cases hn : n < 5
  · have z : a 0 = 1 := by decide
    interval_cases n <;> norm_num [z, odd 1 (by decide), odd 3 (by decide),
      even 2 (by decide) (by decide), even 4 (by decide) (by decide)]
  · simp (disch := omega) only [if_pos, if_neg]
    linarith [recn n (by omega)]
