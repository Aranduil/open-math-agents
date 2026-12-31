import OMAStatements.S_oeis_a282123

-- Credit: @RiverMint78

open OMA.S_oeis_a282123 PowerSeries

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

-- After one step, complementing Rule 430 gives Rule 553.
private abbrev off (n : ℕ) (x y : ℤ) := !(cell 430 n x y)

private theorem step (t : ℕ) (x y : ℤ) :
    off (t+1) x y = R (off t x y) (off t (x+1) y)
      (off t (x-1) y) (off t x (y+1)) (off t x (y-1)) := by
  have tr : ∀ a b c d e : Bool,
      (!(Nat.testBit 430 (a.toNat+2*(b.toNat+c.toNat+d.toNat+e.toNat)))) =
      R (!a) (!b) (!c) (!d) (!e) := by decide
  exact tr (cell 430 t x y) (cell 430 t (x+1) y) (cell 430 t (x-1) y)
    (cell 430 t x (y+1)) (cell 430 t x (y-1))

private structure Grid (m : ℕ) : Prop where
  v : ∀ x y, off (2*m+1) (2*x) (2*y) = f m x y
  h : ∀ x y, off (2*m+1) (2*x+1) (2*y) = (f m x y && f m (x+1) y)
  k : ∀ x y, off (2*m+1) (2*x) (2*y+1) = (f m x y && f m x (y+1))
  c : ∀ x y, off (2*m+1) (2*x+1) (2*y+1) = true

private theorem first (x y : ℤ) :
    off 1 x y = decide (1 < x.natAbs+y.natAbs) := by
  by_cases h : 1 < x.natAbs+y.natAbs
  · have e (i j : ℤ) (hn : 0 < i.natAbs+j.natAbs) : cell 430 0 i j = false := by
      rw [cell,decide_eq_false_iff_not]; omega
    unfold off
    simp only [cell.eq_2]
    rw [e x y (by omega), e (x+1) y (by omega), e (x-1) y (by omega),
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
private theorem axis (m k : ℕ) (hk : k ≤ 2*m+2) :
    off (2*m+2) k 0 = decide (k < 2*m+2 ∧ k%2 = 0) := by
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

private theorem readCell (n k : ℕ) (hk : k ≤ n) :
    cell 430 n k 0 = true ↔ ¬2 ∣ n ∨ k = n ∨ ¬2 ∣ k := by
  obtain rfl | ⟨m,rfl|rfl⟩ : n = 0 ∨ ∃ m, n = 2*m+1 ∨ n = 2*m+2 := by
    by_cases h : n = 0
    · exact .inl h
    · exact .inr ⟨(n-1)/2,by omega⟩
  · obtain rfl : k = 0 := by omega
    simp [cell]
  · have g := grid m
    have h : off (2*m+1) k 0 = false := by
      obtain ⟨i, rfl | rfl⟩ : ∃ i, k = 2*i ∨ k = 2*i+1 := ⟨k/2,by omega⟩
      · push_cast
        rw [show (0:ℤ) = 2*0 by rfl, g.v, inside m i (by omega)]
      · push_cast
        rw [show (0:ℤ) = 2*0 by rfl, g.h, inside m i (by omega)]
        rfl
    simp only [off, Bool.not_eq_false'] at h
    simp [h]
  · have h := axis m k hk
    unfold off at h
    cases e : cell 430 (2*m+2) k 0 <;> simp [e] at h ⊢ <;> omega

private theorem readLeft (n k : ℕ) (hk : k ≤ n) :
    cell 430 n ((k:ℤ)-n) 0 = true ↔ ¬2 ∣ n ∨ k = 0 ∨ ¬2 ∣ k := by
  have sym (t : ℕ) : ∀ x y, cell 430 t (-x) y = cell 430 t x y := by
    induction t <;> unfold cell <;> grind
  rw [show (k:ℤ)-n = -((n-k:ℕ):ℤ) by omega, sym, readCell _ _ (by omega)]
  omega

private theorem shift (n : ℕ) :
    a (n+2) = 4 * a n + (if 2 ∣ n then 2 else 3) := by
  rw [a, Finset.sum_range_succ, Finset.sum_range_succ, a, Finset.mul_sum, add_assoc]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have h := Finset.mem_range.mp hk
    simp only [readLeft _ k (by omega : k ≤ n+2), readLeft n k (by omega),
      show n+2-k = n-k+2 by omega, pow_add]
    split_ifs <;> first | ring1 | omega
  · simp only [readLeft _ _ le_rfl, readLeft (n+2) (n+1) (by omega),
      show n+2-(n+1)=1 by omega, Nat.sub_self, pow_zero, pow_one]
    grind

private theorem value : ∀ n : ℕ, (a n : ℚ) = (-5 - (-2 : ℚ) ^ n + (-1 : ℚ) ^ n + 11 * (2 : ℚ) ^ n) / 6 := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => have z : a 0 = 1 := by decide
            norm_num [z]
  | one => have o : a 1 = 3 := by decide
           norm_num [o]
  | more n ih _ =>
    rw [shift]
    push_cast
    rw [ih]
    rcases Nat.even_or_odd n with he|ho
    · have e := even_iff_two_dvd.mp he
      simp [e,pow_add, he.neg_one_pow, neg_pow]
      ring
    · have e := Nat.not_even_iff_odd.mpr ho
      rw [even_iff_two_dvd] at e
      simp [e,pow_add, ho.neg_one_pow, neg_pow]
      ring

theorem OMA.solution : type_of% @OMA.S_oeis_a282123.main := by
  refine ⟨value, ?_, ?_⟩
  · intro n h
    obtain ⟨k,rfl⟩ : ∃ k, n=k+4 := ⟨n-4, by omega⟩
    simp only [Nat.reduceSubDiff, value, pow_add]
    ring
  · rw [show ((1-X)*(1+X)*(1-2*X)*(1+2*X) : ℚ⟦X⟧) = 1-5*X^2+4*X^4 by ring]
    ext n
    simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub,
      ← map_ofNat (C : ℚ →+* _), coeff_mul_X_pow', coeff_mul_C, coeff_mk,
      coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
    by_cases h : n < 4
    · interval_cases n <;> norm_num [value]
    · obtain ⟨k,rfl⟩ : ∃ k, n=k+4 := ⟨n-4, by omega⟩
      simp (disch := omega) only [if_pos, if_neg, Nat.reduceSubDiff, value, pow_add]
      ring
