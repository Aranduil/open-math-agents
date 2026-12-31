import OMAStatements.S_oeis_a281146_c2

open OMA.S_oeis_a281146_c2
open PowerSeries

private def radius (x y : ℤ) : ℕ := (|x| + |y|).toNat

private def lit : ℕ → ℕ → Bool
  | 0, d => decide (d = 0)
  | n + 1, d => decide (d = 0 ∨ n + 1 < d ∨ d % 2 = 0 ∧ d + 2 ≤ n + 1)

private def rule (c : Bool) (s : Nat) : Bool :=
  Nat.testBit 515 (c.toNat + 2 * s)

private theorem rule_cases (c a b d e : Bool) :
    rule c (a.toNat + b.toNat + d.toNat + e.toNat) =
      (!(a || b || d || e) || (c && a && b && d && e)) := by
  cases c <;> cases a <;> cases b <;> cases d <;> cases e <;> decide

private theorem radial_zero (n : ℕ) :
    (!(lit n 1) || (lit n 0 && lit n 1)) = lit (n+1) 0 := by
  cases n <;> simp [lit]

private theorem radial_pos (n d : ℕ) (hd : 0 < d) :
    (!(lit n (d-1) || lit n (d+1)) ||
      (lit n d && lit n (d-1) && lit n (d+1))) = lit (n+1) d := by
  rw [Bool.eq_iff_iff]
  cases n <;> simp [lit, Bool.not_eq_true_eq_eq_false] <;> omega

private theorem abs_step (x : ℤ) :
    (|x-1| = |x|-1 ∧ |x+1| = |x|+1) ∨
    (|x-1| = |x|+1 ∧ |x+1| = |x|-1) ∨
    (x = 0 ∧ |x-1| = |x|+1 ∧ |x+1| = |x|+1) := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · right; left
    rw [abs_of_nonpos (show x-1 ≤ 0 by omega), abs_of_nonpos (show x+1 ≤ 0 by omega),
      abs_of_nonpos (le_of_lt h)]
    omega
  · right; right; norm_num
  · left
    rw [abs_of_nonneg (show 0 ≤ x-1 by omega), abs_of_nonneg (show 0 ≤ x+1 by omega),
      abs_of_nonneg (le_of_lt h)]
    omega

private theorem state_radial (n : ℕ) (x y : ℤ) :
    state n x y = lit n (radius x y) := by
  induction n generalizing x y with
  | zero =>
    change decide (x = 0 ∧ y = 0) = decide ((|x| + |y|).toNat = 0)
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    have hx := abs_nonneg x
    have hy := abs_nonneg y
    rw [Int.toNat_eq_zero]
    constructor
    · rintro ⟨rfl, rfl⟩
      simp
    · intro h
      exact ⟨abs_eq_zero.mp (by omega), abs_eq_zero.mp (by omega)⟩
  | succ n ih =>
    simp only [state, ih]
    change rule _ _ = _
    rw [rule_cases]
    have hx := abs_nonneg x
    have hy := abs_nonneg y
    have plus (z : ℤ) (h : z = |x| + |y| + 1) : z.toNat = radius x y + 1 := by
      unfold radius
      omega
    have minus (z : ℤ) (h : z = |x| + |y| - 1) : z.toNat = radius x y - 1 := by
      unfold radius
      omega
    rcases abs_step x with ⟨hx₁,hx₂⟩ | ⟨hx₁,hx₂⟩ | ⟨hx₀,hx₁,hx₂⟩ <;>
      rcases abs_step y with ⟨hy₁,hy₂⟩ | ⟨hy₁,hy₂⟩ | ⟨hy₀,hy₁,hy₂⟩
    all_goals
      simp only [radius]
      try (subst x; subst y; exact (by simpa using radial_zero n))
    all_goals
      change _ = lit (n+1) (radius x y)
      have hpos : 0 < radius x y := by
        unfold radius
        have h1 := abs_nonneg (x-1)
        have h2 := abs_nonneg (x+1)
        have h3 := abs_nonneg (y-1)
        have h4 := abs_nonneg (y+1)
        omega
      rw [← radial_pos n _ hpos]
      first | rw [minus _ (by omega : |x-1| + |y| = _)] | rw [plus _ (by omega : |x-1| + |y| = _)]
      first | rw [minus _ (by omega : |x+1| + |y| = _)] | rw [plus _ (by omega : |x+1| + |y| = _)]
      first | rw [minus _ (by omega : |x| + |y-1| = _)] | rw [plus _ (by omega : |x| + |y-1| = _)]
      first | rw [minus _ (by omega : |x| + |y+1| = _)] | rw [plus _ (by omega : |x| + |y+1| = _)]
      generalize lit n (radius x y - 1) = b
      generalize lit n (radius x y + 1) = c
      rw [← show radius x y = (|x| + |y|).toNat by rfl]
      generalize lit n (radius x y) = e
      cases b <;> cases c <;> cases e <;> rfl

private theorem axis (n j : ℕ) : state n (j : ℤ) 0 = lit n j := by
  rw [state_radial]
  simp [radius, abs_of_nonneg]

private theorem jump (n : ℕ) (hn : 2 ≤ n) : a (n+2) = 10^(n+2) + a n := by
  unfold a
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [axis]
  have h0 : lit (n+2) 0 = true := by
    cases n <;> simp [lit]
  have h1 : lit (n+2) 1 = false := by
    cases n <;> simp [lit] at * <;> omega
  rw [h0, h1]
  simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, zero_mul,
    add_zero, one_mul, Nat.sub_zero]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have h : lit (n+2) (j+1+1) = lit n j := by
    rw [Bool.eq_iff_iff]
    cases n with
    | zero => omega
    | succ n =>
      simp only [lit, decide_eq_true_eq]
      omega
  rw [h, show n+2-(j+1+1) = n-j by omega]

private theorem a0 : a 0 = 1 := by decide
private theorem a1 : a 1 = 10 := by decide
private theorem a2 : a 2 = 100 := by decide
private theorem a3 : a 3 = 1000 := by decide
private theorem a4 : a 4 = 10100 := by decide

private theorem closed (n : ℕ) (hn : 2 ≤ n) :
    99 * (a n : ℚ) = 100 * (10^n - if n % 2 = 0 then 1 else 10) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    cases k with
    | zero => norm_num [a2]
    | succ k =>
      cases k with
      | zero => norm_num [a3]
      | succ k =>
        have hh := ih (2+k) (by omega) (by omega)
        rw [show 2 + (k+1+1) = (2+k)+2 by omega, jump _ (by omega)]
        push_cast
        rw [mul_add, hh, show (2+k+2)%2 = (2+k)%2 by omega, pow_add]
        ring

private theorem recurrence (n : ℕ) (hn : 4 < n) :
    a n = 10 * a (n-1) + a (n-2) - 10 * a (n-3) := by
  have h := jump (n-2) (by omega)
  have h' := jump (n-3) (by omega)
  rw [show n-2+2 = n by omega] at h
  rw [show n-3+2 = n-1 by omega] at h'
  rw [h, h']
  have hp : (10 : ℤ)^n = 10 * 10^(n-1) := by
    conv_lhs => rw [show n = (n-1)+1 by omega, pow_succ]
    ring
  rw [hp]
  ring

private theorem series :
    mk a * ((1 - X) * (1 + X) * (1 - 10 * X)) =
      (1 - X ^ 2 + 100 * X ^ 4 : PowerSeries ℤ) := by
  have he : mk a * ((1-X)*(1+X)*(1-10*X)) =
      mk a - C 10 * (mk a * X^1) - mk a * X^2 + C 10 * (mk a * X^3) := by
    simp only [map_ofNat]
    ring
  rw [he, show (100 : PowerSeries ℤ) = C 100 by simp]
  ext n
  simp only [map_add, map_sub, coeff_C_mul]
  simp only [coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X_pow]
  by_cases h : n ≤ 4
  · interval_cases n <;> norm_num [a0, a1, a2, a3, a4]
  · simp only [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
      if_pos (show 3 ≤ n by omega), if_neg (show n ≠ 0 by omega),
      if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 4 by omega)]
    rw [recurrence n (by omega)]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a281146_c2.main := by
  refine ⟨?_, ?_, recurrence, series⟩
  · intro n hn hp
    have h := closed n hn
    rw [if_pos hp] at h
    linarith
  · intro n hn hp
    have h := closed n hn
    rw [if_neg (by omega)] at h
    linarith
