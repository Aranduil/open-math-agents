import OMAStatements.S_oeis_a282124



open OMA.S_oeis_a282124 PowerSeries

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
private abbrev off (n : ℕ) (x y : ℤ) := !(state n x y)

private theorem step (t : ℕ) (x y : ℤ) :
    off (t+1) x y = R (off t x y) (off t (x+1) y)
      (off t (x-1) y) (off t x (y+1)) (off t x (y-1)) := by
  have tr : ∀ a b c d e : Bool,
      (!(Nat.testBit 430 (a.toNat+2*(c.toNat+b.toNat+e.toNat+d.toNat)))) =
      R (!a) (!b) (!c) (!d) (!e) := by decide
  exact tr (state t x y) (state t (x+1) y) (state t (x-1) y)
    (state t x (y+1)) (state t x (y-1))

private structure Grid (m : ℕ) : Prop where
  v : ∀ x y, off (2*m+1) (2*x) (2*y) = f m x y
  h : ∀ x y, off (2*m+1) (2*x+1) (2*y) = (f m x y && f m (x+1) y)
  k : ∀ x y, off (2*m+1) (2*x) (2*y+1) = (f m x y && f m x (y+1))
  c : ∀ x y, off (2*m+1) (2*x+1) (2*y+1) = true

private theorem first (x y : ℤ) :
    off 1 x y = decide (1 < x.natAbs+y.natAbs) := by
  by_cases h : 1 < x.natAbs+y.natAbs
  · have e (i j : ℤ) (hn : 0 < i.natAbs+j.natAbs) : state 0 i j = false := by
      rw [state,decide_eq_false_iff_not]; omega
    unfold off
    rw [state.eq_2, e x y (by omega), e (x+1) y (by omega), e (x-1) y (by omega),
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
    state n k 0 = true ↔ ¬2 ∣ n ∨ k = n ∨ ¬2 ∣ k := by
  obtain rfl | ⟨m,rfl|rfl⟩ : n = 0 ∨ ∃ m, n = 2*m+1 ∨ n = 2*m+2 := by
    by_cases h : n = 0
    · exact .inl h
    · exact .inr ⟨(n-1)/2,by omega⟩
  · obtain rfl : k = 0 := by omega
    simp [state]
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
    cases e : state (2*m+2) k 0 <;> simp [e] at h ⊢ <;> omega

private theorem shift (n : ℕ) :
    a (n+2) = a n + (2:ℤ)^(n+1) + (if 2 ∣ n then 0 else (2:ℤ)^(n+2)) := by
  have rep (t : ℕ) : a t = ∑ j ∈ Finset.range (t+1),
      if state t j 0 then (2:ℤ)^(t-j) else 0 := by
    unfold a
    refine Finset.sum_congr rfl fun j _ => ?_
    cases state t j 0 <;> simp
  rw [rep, Finset.sum_range_succ', Finset.sum_range_succ', rep]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have h := Finset.mem_range.mp hk
      simp only [readCell (n+2) (k+1+1) (by omega), readCell n k (by omega),
        show n+2-(k+1+1) = n-k by omega]
      grind
    · simp only [readCell (n+2) (0+1) (by omega),show n+2-(0+1) = n+1 by omega]
      grind
  · simp only [readCell (n+2) 0 (by omega), Nat.sub_zero]
    grind

private theorem value (n : ℕ) :
    3*a n = -1 + 2*(-1)^n - (-1)^n * 2^(1+n) + 2^(2+n) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih _ =>
    rw [shift]
    rcases Nat.even_or_odd n with h|h
    · rw [if_pos (even_iff_two_dvd.mp h)]
      simp only [pow_add,h.neg_one_pow] at ih ⊢
      linarith
    · rw [if_neg (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr h)]
      simp only [pow_add,h.neg_one_pow] at ih ⊢
      linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a282124.main := by
  have recn (n : ℕ) (hn : 3 < n) : a n = 5*a (n-2) - 4*a (n-4) := by
    obtain ⟨k,rfl⟩ : ∃ k, n=k+4 := ⟨n-4,by omega⟩
    simp only [Nat.reduceSubDiff]
    apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
    linear_combination (norm := (simp only [pow_add]; ring))
      value (k+4) - 5*value (k+2) + 4*value k
  refine ⟨?_,recn,?_,?_,?_,?_,?_⟩
  · intro n
    have e := value n
    qify at e
    linarith
  · rw [show ((1-X)*(1+X)*(1-2*X)*(1+2*X) : ℤ⟦X⟧) = 1-5*X^2+4*X^4 by ring]
    ext n
    simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub,
      ← map_ofNat (C : ℤ →+* _), coeff_mul_X_pow', coeff_mul_C, coeff_mk,
      coeff_one, coeff_C_mul, coeff_X, coeff_C]
    by_cases h : n < 4
    · interval_cases n <;> norm_num <;> decide
    · simp (disch := omega) only [if_pos,if_neg]
      linarith [recn n (by omega)]
  · have j (n : ℕ) : 3*a001045 (n+1) = 2^(n+1) + (-1)^n := by
      induction n using Nat.twoStepInduction with
      | zero => decide
      | one => decide
      | more n ih jh =>
        rw [a001045]
        simp only [pow_succ] at *
        linarith
    intro n
    have v := value n
    have r := j n
    rcases Nat.even_or_odd n with h|h
    · rw [if_pos h]
      simp only [h.neg_one_pow,pow_add] at v r
      linarith
    · rw [if_neg (Nat.not_even_iff_odd.mpr h)]
      simp only [h.neg_one_pow,pow_add] at v r
      linarith
  · intro n
    have h := value (n+4)
    have k := value n
    unfold a081631
    rw [show (-2:ℤ)^n = (-1)^n*2^n by rw [← mul_pow]; norm_num]
    simp only [pow_add] at h k
    linarith
  · intro n
    have h := value (2*n+1)
    rw [Odd.neg_one_pow (show Odd (2*n+1) from ⟨n,rfl⟩)] at h
    simp only [pow_add] at h ⊢
    linarith
  · have tr (n : ℕ) : a098646 (n+1) = 2^(n+1)*(2-(-1)^n) := by
      induction n using Nat.twoStepInduction with
      | zero => decide
      | one => decide
      | more n ih _ =>
        have sq : krawtchouk^2 = (4:ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by decide
        rw [show n+2+1 = n+1+2 by omega, a098646, pow_add, sq,
            Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, ← a098646, ih]
        ring
    intro n
    rw [shift,tr]
    rcases Nat.even_or_odd n with h|h
    · rw [if_pos (even_iff_two_dvd.mp h), h.neg_one_pow]
      ring
    · rw [if_neg (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr h), h.neg_one_pow]
      ring
