import OMAStatements.S_oeis_a285646_c2

open OMA.S_oeis_a285646_c2
open PowerSeries

private def cross (k x y : ℤ) : Prop :=
  (x = 0 ∧ -k ≤ y ∧ y ≤ k) ∨ (y = 0 ∧ -k ≤ x ∧ x ≤ k)

private def evenCell (k x y : ℤ) : Prop :=
  cross k x y ∨ (3 ≤ k ∧ -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1)

private def oddHole (k x y : ℤ) : Prop :=
  cross (k + 1) x y ∨
    ((x = 1 ∨ x = -1) ∧ -k ≤ y ∧ y ≤ k) ∨
    ((y = 1 ∨ y = -1) ∧ -k ≤ x ∧ x ≤ k)

private instance (k x y : ℤ) : Decidable (evenCell k x y) := by
  unfold evenCell cross
  infer_instance

private instance (k x y : ℤ) : Decidable (oddHole k x y) := by
  unfold oddHole cross
  infer_instance

private def update65 (c l r d u : Bool) : Bool :=
  (65 : ℕ).testBit (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

private theorem update65_true (c l r d u : Bool) :
    update65 c l r d u = true ↔
      c = false ∧ ((l = false ∧ r = false ∧ d = false ∧ u = false) ∨
        (l = false ∧ r = true ∧ d = true ∧ u = true) ∨
        (l = true ∧ r = false ∧ d = true ∧ u = true) ∨
        (l = true ∧ r = true ∧ d = false ∧ u = true) ∨
        (l = true ∧ r = true ∧ d = true ∧ u = false)) := by
  cases c <;> cases l <;> cases r <;> cases d <;> cases u <;> decide

set_option maxHeartbeats 4500000 in
private theorem stepEven (k x y : ℤ) (hk : 0 ≤ k) :
    update65 (decide (evenCell k x y)) (decide (evenCell k (x-1) y))
      (decide (evenCell k (x+1) y)) (decide (evenCell k x (y-1)))
      (decide (evenCell k x (y+1))) = decide (¬oddHole k x y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [update65_true, decide_eq_true_eq, decide_eq_false_iff_not]
  unfold evenCell oddHole cross
  first | grind (splits := 40) | omega

set_option maxHeartbeats 4500000 in
private theorem stepOdd (k x y : ℤ) (hk : 0 ≤ k) :
    update65 (decide (¬oddHole k x y)) (decide (¬oddHole k (x-1) y))
      (decide (¬oddHole k (x+1) y)) (decide (¬oddHole k x (y-1)))
      (decide (¬oddHole k x (y+1))) = decide (evenCell (k+1) x y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [update65_true, decide_eq_true_eq, decide_eq_false_iff_not, not_not]
  unfold evenCell oddHole cross
  first | grind (splits := 40) | omega

private theorem states (k : ℕ) :
    (∀ x y, state 65 (2*k) x y = decide (evenCell k x y)) ∧
    (∀ x y, state 65 (2*k+1) x y = decide (¬oddHole k x y)) := by
  have oddStep (k : ℕ) (h : ∀ x y, state 65 (2*k) x y = decide (evenCell k x y)) :
      ∀ x y, state 65 (2*k+1) x y = decide (¬oddHole k x y) := by
    intro x y
    change update65 (state 65 (2*k) x y) (state 65 (2*k) (x-1) y)
      (state 65 (2*k) (x+1) y) (state 65 (2*k) x (y-1))
      (state 65 (2*k) x (y+1)) = _
    simp only [h]
    exact stepEven _ _ _ (by positivity)
  induction k with
  | zero =>
    have h : ∀ x y, state 65 (2*0) x y = decide (evenCell 0 x y) := by
      intro x y
      apply Bool.eq_iff_iff.mpr
      simp only [state, decide_eq_true_eq]
      unfold evenCell cross
      omega
    exact ⟨by simpa using h, oddStep 0 (by simpa using h)⟩
  | succ k ih =>
    have h : ∀ x y, state 65 (2*(k+1)) x y = decide (evenCell (↑(k+1) : ℤ) x y) := by
      intro x y
      rw [show 2*(k+1) = (2*k+1)+1 by omega]
      change update65 (state 65 (2*k+1) x y) (state 65 (2*k+1) (x-1) y)
        (state 65 (2*k+1) (x+1) y) (state 65 (2*k+1) x (y-1))
        (state 65 (2*k+1) x (y+1)) = _
      simpa only [ih.2, Nat.cast_add, Nat.cast_one] using
        (stepOdd (↑k : ℤ) x y (by positivity))
    exact ⟨h, oddStep (k+1) h⟩


private theorem diagEven (n i : ℕ) (hn : 4 < n) (hp : n % 2 = 0) :
    state 65 n i i = decide (i = 0 ∨ i = 1) := by
  rw [show n = 2*(n/2) by omega, (states (n/2)).1]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  unfold evenCell cross
  omega

private theorem diagOdd (n i : ℕ) (hn : 4 < n) (hp : n % 2 = 1) :
    state 65 n i i = decide (2 ≤ i) := by
  rw [show n = 2*(n/2)+1 by omega, (states (n/2)).2]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  unfold oddHole cross
  omega

private theorem firstTwo (m : ℕ) :
    a (m+2) = ((state 65 (m+2) 0 0).toNat : ℤ) * 2^(m+2) +
      ((state 65 (m+2) 1 1).toNat : ℤ) * 2^(m+1) +
      ∑ i ∈ Finset.range (m+1), ((state 65 (m+2) (↑(i+2)) (↑(i+2))).toNat : ℤ) *
        2^(m-i) := by
  unfold a digits
  rw [Finset.sum_range_succ']
  rw [Finset.sum_range_succ']
  have hs (i : ℕ) : m+2-(i+1+1) = m-i := by omega
  simp only [hs, Nat.cast_zero, Nat.cast_one, Nat.sub_zero, show m+2-1=m+1 by omega]
  ring

private theorem geom (m : ℕ) : ∑ i ∈ Finset.range (m+1), (2 : ℤ)^(m-i) = 2^(m+1)-1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [show ∀ i : ℕ, m+1-(i+1)=m-i from fun i => by omega, Nat.sub_zero]
    rw [ih, pow_succ (2 : ℤ) (m+1)]
    ring

private theorem valueEven (n : ℕ) (hn : 4 < n) (hp : n % 2 = 0) :
    a n = 3 * 2^(n-1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  rw [firstTwo]
  have hz (i : ℕ) : state 65 (m+2) (↑(i+2)) (↑(i+2)) = false := by
    rw [diagEven _ _ hn hp, decide_eq_false_iff_not]
    omega
  have h0 : state 65 (m+2) 0 0 = true := by
    simpa using diagEven (m+2) 0 hn hp
  have h1 : state 65 (m+2) 1 1 = true := by
    simpa using diagEven (m+2) 1 hn hp
  simp only [h0, h1, hz]
  simp [pow_succ] <;> ring

private theorem valueOdd (n : ℕ) (hn : 4 < n) (hp : n % 2 = 1) :
    a n = 2^(n-1)-1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  rw [firstTwo]
  have ho (i : ℕ) : state 65 (m+2) (↑(i+2)) (↑(i+2)) = true := by
    rw [diagOdd _ _ hn hp, decide_eq_true_eq]
    omega
  have h0 : state 65 (m+2) 0 0 = false := by
    simpa using diagOdd (m+2) 0 hn hp
  have h1 : state 65 (m+2) 1 1 = false := by
    simpa using diagOdd (m+2) 1 hn hp
  simp only [h0, h1, ho]
  simpa using geom m

private theorem recurrence (n : ℕ) (h : 8 < n) : a n = 5*a (n-2)-4*a (n-4) := by
  have p (j : ℕ) (hj : j ≤ 4) : (2 : ℤ)^(n-j-1) = 2^(n-5) * 2^(4-j) := by
    rw [← pow_add]
    congr 1
    omega
  have p0 : (2 : ℤ)^(n-1) = 2^(n-5)*2^4 := by
    simpa only [Nat.sub_zero] using p 0 (by decide)
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · rw [valueEven n (by omega) he, valueEven (n-2) (by omega) (by omega),
      valueEven (n-4) (by omega) (by omega), p0,
      p 2 (by decide), p 4 (by decide)]
    norm_num <;> ring
  · rw [valueOdd n (by omega) ho, valueOdd (n-2) (by omega) (by omega),
      valueOdd (n-4) (by omega) (by omega), p0,
      p 2 (by decide), p 4 (by decide)]
    norm_num <;> ring

private theorem initial : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 4 ∧ a 3 = 3 ∧ a 4 = 16 := by
  decide

theorem OMA.solution : type_of% @OMA.S_oeis_a285646_c2.main := by
  refine ⟨?_, valueEven, valueOdd, recurrence⟩
  have hz (c : ℤ) (k n : ℕ) :
      coeff n (mk a * (C c * X^k)) = c * (if k ≤ n then a (n-k) else 0) := by
    rw [show mk a * (C c * X^k) = C c * (mk a * X^k) by ring,
      coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  rw [show ((1-X)*(1+X)*(1-2*X)*(1+2*X) : ℤ⟦X⟧) = 1-C 5*X^2+C 4*X^4 by
    norm_num <;> ring]
  rw [mul_add, mul_sub, mul_one]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, coeff_mk, hz, coeff_one, coeff_X, coeff_X_pow,
    show (2 : ℤ⟦X⟧) = C 2 by norm_num, show (4 : ℤ⟦X⟧) = C 4 by norm_num,
    show (32 : ℤ⟦X⟧) = C 32 by norm_num, coeff_C_mul_X_pow]
  by_cases hn : 8 < n
  · simp only [if_pos (show 2 ≤ n by omega), if_pos (show 4 ≤ n by omega),
      if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
      if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 5 by omega), if_neg (show n ≠ 6 by omega),
      if_neg (show n ≠ 8 by omega)]
    rw [recurrence n hn]
    ring
  · obtain ⟨h0,h1,h2,h3,h4⟩ := initial
    have h5 := valueOdd 5 (by decide) (by decide)
    have h6 := valueEven 6 (by decide) (by decide)
    have h7 := valueOdd 7 (by decide) (by decide)
    have h8 := valueEven 8 (by decide) (by decide)
    interval_cases n <;> norm_num [h0,h1,h2,h3,h4,h5,h6,h7,h8]
