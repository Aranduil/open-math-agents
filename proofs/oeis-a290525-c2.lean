import OMAStatements.S_oeis_a290525_c2

open OMA.S_oeis_a290525_c2 PowerSeries


private def rad (x y : ℤ) := |x| + |y|

private lemma rad_moves (x y : ℤ) :
    (rad (x-1) y = rad x y - 1 ∨ rad (x-1) y = rad x y + 1) ∧
    (rad (x+1) y = rad x y - 1 ∨ rad (x+1) y = rad x y + 1) ∧
    (rad x (y-1) = rad x y - 1 ∨ rad x (y-1) = rad x y + 1) ∧
    (rad x (y+1) = rad x y - 1 ∨ rad x (y+1) = rad x y + 1) := by
  have down (z : ℤ) : |z-1| = |z|-1 ∨ |z-1| = |z|+1 := by
    by_cases h : 1 ≤ z
    · left
      rw [abs_of_nonneg (by omega : 0 ≤ z-1), abs_of_nonneg (by omega : 0 ≤ z)]
    · right
      rw [abs_of_nonpos (by omega : z-1 ≤ 0), abs_of_nonpos (by omega : z ≤ 0)]
      omega
  have up (z : ℤ) : |z+1| = |z|-1 ∨ |z+1| = |z|+1 := by
    have hz := down (-z)
    rw [show -z-1 = -(z+1) by omega, abs_neg, abs_neg] at hz
    exact hz
  unfold rad
  have h₁ := down x
  have h₂ := up x
  have h₃ := down y
  have h₄ := up y
  omega

private lemma rad_near (n x y : ℤ) (hn : 1 ≤ n) (h : rad x y ≤ n+1) :
    rad (x-1) y ≤ n ∨ rad (x+1) y ≤ n ∨ rad x (y-1) ≤ n ∨ rad x (y+1) ≤ n := by
  unfold rad at *
  by_cases hx : 0 < x
  · left
    rw [abs_of_nonneg (by omega : 0 ≤ x-1), abs_of_nonneg (by omega : 0 ≤ x)] at *
    omega
  by_cases hx' : x < 0
  · right; left
    rw [abs_of_nonpos (by omega : x+1 ≤ 0), abs_of_nonpos (by omega : x ≤ 0)] at *
    omega
  have hx0 : x = 0 := by omega
  subst x
  by_cases hy : 0 < y
  · right; right; left
    rw [abs_of_nonneg (by omega : 0 ≤ y-1), abs_of_nonneg (by omega : 0 ≤ y)] at *
    omega
  by_cases hy' : y < 0
  · right; right; right
    rw [abs_of_nonpos (by omega : y+1 ≤ 0), abs_of_nonpos (by omega : y ≤ 0)] at *
    omega
  have hy0 : y = 0 := by omega
  subst y
  left
  norm_num
  omega

private def cell (c l r d u : Bool) :=
  Nat.testBit 833 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

private lemma cell_full (c : Bool) : cell c true true true true = true := by
  cases c <;> decide

private lemma cell_on (l r d u : Bool) :
    cell true l r d u = (l && r && d && u) := by
  cases l <;> cases r <;> cases d <;> cases u <;> decide

private lemma exterior (n : ℕ) (x y : ℤ) (hn : 1 ≤ n) (h : (n : ℤ) < rad x y) :
    state n x y = true := by
  have ⟨hl, hr, hd, hu⟩ := rad_moves x y
  cases n with
  | zero => omega
  | succ n =>
    change cell (state n x y) (state n (x-1) y) (state n (x+1) y)
      (state n x (y-1)) (state n x (y+1)) = true
    by_cases hn0 : n = 0
    · subst n
      have init (p q : ℤ) (h : 0 < rad p q) : state 0 p q = false := by
        unfold rad at h
        simp [state, show ¬ (p = 0 ∧ q = 0) by rintro ⟨rfl, rfl⟩; simp at h]
      rw [init x y (by omega), init (x-1) y (by omega), init (x+1) y (by omega),
        init x (y-1) (by omega), init x (y+1) (by omega)]
      decide
    · rw [exterior n (x-1) y (by omega) (by omega), exterior n (x+1) y (by omega) (by omega),
        exterior n x (y-1) (by omega) (by omega), exterior n x (y+1) (by omega) (by omega)]
      exact cell_full _
termination_by n

private def lit (n : ℕ) (x y : ℤ) : Bool :=
  !decide (rad x y ≤ (n : ℤ) ∧ rad x y % 2 = (n : ℤ) % 2)

private lemma pattern (n : ℕ) (hn : 3 ≤ n) (x y : ℤ) : state n x y = lit n x y := by
  induction n, hn using Nat.le_induction generalizing x y with
  | base =>
    by_cases h : (3 : ℤ) < rad x y
    · rw [exterior 3 x y (by omega) h]
      simp [lit, show ¬ rad x y ≤ 3 by omega]
    · unfold rad at h
      have ha := abs_nonneg x
      have hb := abs_nonneg y
      obtain ⟨hx, hx'⟩ := abs_le.mp (show |x| ≤ 3 by omega)
      obtain ⟨hy, hy'⟩ := abs_le.mp (show |y| ≤ 3 by omega)
      interval_cases x <;> interval_cases y <;> decide
  | succ n hn ih =>
    change cell (state n x y) (state n (x-1) y) (state n (x+1) y)
      (state n x (y-1)) (state n x (y+1)) = lit (n+1) x y
    rw [ih, ih, ih, ih, ih]
    have ⟨hl, hr, hd, hu⟩ := rad_moves x y
    by_cases hp : rad x y % 2 = (n : ℤ) % 2
    · have on (p q : ℤ) (hm : rad p q = rad x y - 1 ∨ rad p q = rad x y + 1) :
          lit n p q = true := by
        simp [lit, show rad p q % 2 ≠ (n : ℤ) % 2 by omega]
      rw [on _ _ hl, on _ _ hr, on _ _ hd, on _ _ hu, cell_full]
      simp [lit, show rad x y % 2 ≠ ((n : ℤ)+1) % 2 by omega]
    · rw [show lit n x y = true by simp [lit, hp], cell_on]
      have on (p q : ℤ) (hm : rad p q = rad x y - 1 ∨ rad p q = rad x y + 1) :
          lit n p q = !decide (rad p q ≤ (n : ℤ)) := by
        simp [lit, show rad p q % 2 = (n : ℤ) % 2 by omega]
      rw [on _ _ hl, on _ _ hr, on _ _ hd, on _ _ hu]
      have hp' : rad x y % 2 = ((n+1 : ℕ) : ℤ) % 2 := by omega
      simp only [lit, hp', and_true]
      by_cases h : rad x y ≤ (n : ℤ)+1
      · have near : rad (x-1) y ≤ (n : ℤ) ∨ rad (x+1) y ≤ (n : ℤ) ∨
            rad x (y-1) ≤ (n : ℤ) ∨ rad x (y+1) ≤ (n : ℤ) := by
          exact rad_near n x y (by omega) (by omega)
        rcases near with h' | h' | h' | h' <;> simp [h, h']
      · have h' : (n : ℤ) < rad x y - 1 := by omega
        simp [h, show ¬ rad (x-1) y ≤ (n : ℤ) by omega,
          show ¬ rad (x+1) y ≤ (n : ℤ) by omega, show ¬ rad x (y-1) ≤ (n : ℤ) by omega,
          show ¬ rad x (y+1) ≤ (n : ℤ) by omega]

private lemma digit_sum (m k : ℕ) (hk : k ≤ m) :
    9 * (∑ i ∈ Finset.range m, if k ≤ i then (10 : ℤ)^i else 0) = 10^m - 10^k := by
  induction m with
  | zero =>
    have : k = 0 := by omega
    subst k
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    by_cases h : k ≤ m
    · simp only [if_pos h]
      rw [mul_add, ih h]
      ring
    · have : k = m+1 := by omega
      subst k
      rw [Finset.sum_eq_zero (fun i hi => if_neg (by have := Finset.mem_range.mp hi; omega))]
      simp [h, pow_succ]

private def cut (n : ℕ) := if n % 2 = 0 then n/2+1 else 0

private lemma value (n : ℕ) (hn : 3 ≤ n) :
    9 * (a n : ℤ) = 10^(n+1) - 10^(cut n) := by
  unfold a
  push_cast
  rw [← Finset.sum_range_reflect (fun i => ((state n ((i : ℤ) - n) ((i : ℤ) - n)).toNat : ℤ) * 10^(n-i)) (n+1)]
  have hs : (∑ i ∈ Finset.range (n+1),
      ((state n ((↑(n+1-1-i) : ℤ) - n) ((↑(n+1-1-i) : ℤ) - n)).toNat : ℤ) *
        10^(n-(n+1-1-i))) =
      ∑ i ∈ Finset.range (n+1), if cut n ≤ i then (10 : ℤ)^i else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have he : (↑(n+1-1-i) : ℤ) - n = -(i : ℤ) := by omega
    have he' : n-(n+1-1-i) = i := by omega
    rw [he, he', pattern n hn]
    have hr : rad (-(i : ℤ)) (-(i : ℤ)) = 2*i := by
      simp [rad, abs_of_nonneg (show (0 : ℤ) ≤ i by omega)]
      omega
    have hc : (rad (-(i : ℤ)) (-(i : ℤ)) ≤ (n : ℤ) ∧
        rad (-(i : ℤ)) (-(i : ℤ)) % 2 = (n : ℤ) % 2) ↔ ¬ cut n ≤ i := by
      rw [hr]
      unfold cut
      split <;> omega
    by_cases h : cut n ≤ i
    · simp [lit, hc, h]
    · simp [lit, hc, h]
  rw [hs]
  apply digit_sum
  unfold cut
  split <;> omega

private lemma cut_relation (n : ℕ) :
    (10 : ℤ)^cut (n+4) = 11 * 10^cut (n+2) - 10 * 10^cut n := by
  have h₂ : (n+2)%2 = n%2 := by omega
  have h₄ : (n+4)%2 = n%2 := by omega
  unfold cut
  rw [h₂, h₄]
  split
  · rw [show (n+4)/2+1 = (n/2+1)+2 by omega,
      show (n+2)/2+1 = (n/2+1)+1 by omega]
    simp [pow_add]
    ring
  · norm_num

private lemma offset (n : ℕ) (hn : 3 ≤ n) :
    9 * (a (n+4) : ℤ) - 11 * (9 * a (n+2)) + 10 * (9 * a n) =
      8910 * 10^(n+1) := by
  rw [value _ (by omega), value _ (by omega), value _ hn, cut_relation]
  rw [show n+4+1 = (n+1)+4 by omega, show n+2+1 = (n+1)+2 by omega]
  simp only [pow_add (10 : ℤ) (n+1) 4, pow_add (10 : ℤ) (n+1) 2]
  ring

private lemma recurrence (n : ℕ) (hn : 7 < n) :
    (a n : ℤ) = 10 * a (n-1) + 11 * a (n-2) - 110 * a (n-3) - 10 * a (n-4) +
      100 * a (n-5) := by
  have h₁ := offset (n-4) (by omega)
  have h₂ := offset (n-5) (by omega)
  rw [show n-4+4 = n by omega, show n-4+2 = n-2 by omega,
    show n-4+1 = (n-5+1)+1 by omega, pow_succ] at h₁
  rw [show n-5+4 = n-1 by omega, show n-5+2 = n-3 by omega] at h₂
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a290525_c2.main := by
  refine ⟨?_, recurrence⟩
  let f : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ))
  let C' : ℤ →+* PowerSeries ℤ := PowerSeries.C
  change f * ((1-X)*(1+X)*(1-10*X)*(1-10*X^2)) = _
  have h : ((1-X)*(1+X)*(1-10*X)*(1-10*X^2) : PowerSeries ℤ) =
      1 - C' 10*X^1 - C' 11*X^2 + C' 110*X^3 + C' 10*X^4 - C' 100*X^5 := by
    simp only [map_ofNat, pow_one]
    ring
  have g : (1 - 10*X^2 + 101*X^3 - 111*X^4 + 110*X^6 - 100*X^7 : PowerSeries ℤ) =
      1 - C' 10*X^2 + C' 101*X^3 - C' 111*X^4 + C' 110*X^6 - C' 100*X^7 := by
    simp only [map_ofNat]
  have hc (n k : ℕ) (c : ℤ) :
      coeff n (f * (C' c * X^k)) = if k ≤ n then c * (a (n-k) : ℤ) else 0 := by
    rw [← mul_assoc, coeff_mul_X_pow', mul_comm f]
    simp only [C', coeff_C_mul, f, coeff_mk]
  have hcR (n k : ℕ) (c : ℤ) : coeff n (C' c * X^k) = if n = k then c else 0 :=
    coeff_C_mul_X_pow c k n
  rw [h, g]
  apply PowerSeries.ext
  intro n
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, hc, hcR, coeff_one,
    show coeff n f = (a n : ℤ) from coeff_mk _ _]
  by_cases hn : 7 < n
  · simp [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
      show 4 ≤ n by omega, show 5 ≤ n by omega, show n ≠ 0 by omega, show n ≠ 2 by omega,
      show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega]
    linarith [recurrence n hn]
  · have h0 : a 0 = 1 := by decide
    have h1 : a 1 = 10 := by decide
    have h2 : a 2 = 101 := by decide
    have h3 := value 3 (by omega)
    have h4 := value 4 (by omega)
    have h5 := value 5 (by omega)
    have h6 := value 6 (by omega)
    have h7 := value 7 (by omega)
    norm_num [cut] at h3 h4 h5 h6 h7
    interval_cases n <;> norm_num [h0, h1, h2] <;> omega
