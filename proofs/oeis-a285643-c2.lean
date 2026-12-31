import OMAStatements.S_oeis_a285643_c2

open OMA.S_oeis_a285643_c2
open PowerSeries

private def near (k x : ℤ) : Bool := decide (-k ≤ x ∧ x ≤ k)

private def evenCell (k x y : ℤ) : Bool :=
  (near 0 x && near k y) || (near 0 y && near k x) ||
    (decide (3 ≤ k) && near 1 x && near 1 y)

private def oddCell (k x y : ℤ) : Bool :=
  !((near 0 x && near (k+1) y) || (near 0 y && near (k+1) x) ||
    (near 1 x && near k y) || (near 1 y && near k x))

private def step (f : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  (65 : ℕ).testBit ((f x y).toNat + 2 * ((f (x-1) y).toNat + (f (x+1) y).toNat +
    (f x (y-1)).toNat + (f x (y+1)).toNat))

private def clip (k x : ℤ) : ℤ :=
  if k ≤ 5 then max (-8) (min 8 x)
  else if x ≤ -3 then max (-8) (min (-3) (x+k-5))
  else if 3 ≤ x then min 8 (max 3 (x-k+5))
  else x

private lemma clip_bounds (k x : ℤ) : -8 ≤ clip k x ∧ clip k x ≤ 8 := by
  unfold clip
  simp only [max_def, min_def]
  split_ifs <;> omega

private lemma near_clip (k x d : ℤ) (hk : 0 ≤ k) (hd : -1 ≤ d ∧ d ≤ 1)
    (j : ℤ) (hj : j = 0 ∨ j = 1 ∨ j = k ∨ j = k+1) :
    near j (x+d) =
      near (if j ≤ 1 then j else if j = k then min k 5 else min k 5+1) (clip k x+d) := by
  unfold near clip
  apply Bool.decide_congr
  simp only [min_def, max_def]
  split_ifs <;> omega

private lemma near_zero_clip (k x d : ℤ) (hk : 0 ≤ k) (hd : -1 ≤ d ∧ d ≤ 1) :
    near 0 (x+d) = near 0 (clip k x+d) := by
  simpa using near_clip k x d hk hd 0 (Or.inl rfl)

private lemma near_one_clip (k x d : ℤ) (hk : 0 ≤ k) (hd : -1 ≤ d ∧ d ≤ 1) :
    near 1 (x+d) = near 1 (clip k x+d) := by
  simpa using near_clip k x d hk hd 1 (Or.inr (Or.inl rfl))

private lemma near_k_clip (k x d : ℤ) (hk : 0 ≤ k) (hd : -1 ≤ d ∧ d ≤ 1) :
    near k (x+d) = near (min k 5) (clip k x+d) := by
  have h := near_clip k x d hk hd k (Or.inr (Or.inr (Or.inl rfl)))
  by_cases h1 : k ≤ 1
  · simpa [h1, min_eq_left (show k ≤ 5 by omega)] using h
  · simpa [h1] using h

private lemma near_next_clip (k x d : ℤ) (hk : 0 ≤ k) (hd : -1 ≤ d ∧ d ≤ 1) :
    near (k+1) (x+d) = near (min k 5+1) (clip k x+d) := by
  have h := near_clip k x d hk hd (k+1) (Or.inr (Or.inr (Or.inr rfl)))
  by_cases h1 : k+1 ≤ 1
  · simpa [h1, min_eq_left (show k ≤ 5 by omega)] using h
  · simpa [h1, show k+1 ≠ k by omega] using h

private lemma cells_clip (k x y d e : ℤ) (hk : 0 ≤ k)
    (hd : -1 ≤ d ∧ d ≤ 1) (he : -1 ≤ e ∧ e ≤ 1) :
    evenCell k (x+d) (y+e) = evenCell (min k 5) (clip k x+d) (clip k y+e) ∧
    oddCell k (x+d) (y+e) = oddCell (min k 5) (clip k x+d) (clip k y+e) ∧
    evenCell (k+1) (x+d) (y+e) = evenCell (min k 5+1) (clip k x+d) (clip k y+e) := by
  have h : decide (3 ≤ k) = decide (3 ≤ min k 5) := by
    apply Bool.decide_congr
    omega
  have h' : decide (3 ≤ k+1) = decide (3 ≤ min k 5+1) := by
    apply Bool.decide_congr
    omega
  simp only [evenCell, oddCell, h, h', near_zero_clip k x d hk hd,
    near_zero_clip k y e hk he, near_one_clip k x d hk hd, near_one_clip k y e hk he,
    near_k_clip k x d hk hd, near_k_clip k y e hk he, near_next_clip k x d hk hd,
    near_next_clip k y e hk he, and_self]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma finite_steps : ∀ (k : Fin 6) (x y : Fin 17),
    let r : ℤ := k.val
    let u : ℤ := (x.val : ℤ)-8
    let v : ℤ := (y.val : ℤ)-8
    step (evenCell r) u v = oddCell r u v ∧
      step (oddCell r) u v = evenCell (r+1) u v := by
  decide

private lemma cells_step (k x y : ℤ) (hk : 0 ≤ k) :
    step (evenCell k) x y = oddCell k x y ∧
      step (oddCell k) x y = evenCell (k+1) x y := by
  have hx := clip_bounds k x
  have hy := clip_bounds k y
  let K : Fin 6 := ⟨(min k 5).toNat, by omega⟩
  let U : Fin 17 := ⟨(clip k x+8).toNat, by omega⟩
  let V : Fin 17 := ⟨(clip k y+8).toNat, by omega⟩
  have hK : (K.val : ℤ) = min k 5 := by dsimp [K]; omega
  have hU : (U.val : ℤ)-8 = clip k x := by dsimp [U]; omega
  have hV : (V.val : ℤ)-8 = clip k y := by dsimp [V]; omega
  have h := finite_steps K U V
  dsimp only at h
  rw [hK, hU, hV] at h
  have c0 := cells_clip k x y 0 0 hk (by decide) (by decide)
  have c1 := cells_clip k x y (-1) 0 hk (by decide) (by decide)
  have c2 := cells_clip k x y 1 0 hk (by decide) (by decide)
  have c3 := cells_clip k x y 0 (-1) hk (by decide) (by decide)
  have c4 := cells_clip k x y 0 1 hk (by decide) (by decide)
  simp only [add_zero, ← sub_eq_add_neg] at c0 c1 c2 c3 c4
  rcases c0 with ⟨e0,o0,n0⟩
  rcases c1 with ⟨e1,o1,_⟩
  rcases c2 with ⟨e2,o2,_⟩
  rcases c3 with ⟨e3,o3,_⟩
  rcases c4 with ⟨e4,o4,_⟩
  simpa only [step, e0, e1, e2, e3, e4, o0, o1, o2, o3, o4, n0] using h

private lemma states (k : ℕ) :
    state 65 (2*k) = evenCell k ∧ state 65 (2*k+1) = oddCell k := by
  have ev : state 65 (2*k) = evenCell k := by
    induction k with
    | zero =>
      funext x y
      simp [state, evenCell, near] <;>
        by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp_all <;> omega
    | succ k ih =>
      funext x y
      have odd : state 65 (2*k+1) = oddCell k := by
        funext u v
        change step (state 65 (2*k)) u v = oddCell k u v
        rw [ih]
        exact (cells_step k u v (by omega)).1
      rw [show 2*(k+1) = (2*k+1)+1 by omega]
      change step (state 65 (2*k+1)) x y = evenCell (↑(k+1 : ℕ)) x y
      rw [odd, Nat.cast_succ]
      exact (cells_step k x y (by omega)).2
  refine ⟨ev, ?_⟩
  funext x y
  change step (state 65 (2*k)) x y = oddCell k x y
  rw [ev]
  exact (cells_step k x y (by omega)).1

private lemma digits_rev (n : ℕ) :
    a n = ∑ j ∈ Finset.range (n+1), ((state 65 n (-(j : ℤ)) (-(j : ℤ))).toNat : ℤ) * 10^j := by
  rw [a, digits, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by simpa using Finset.mem_range.mp hi
  simp only [Nat.add_sub_cancel]
  rw [Nat.cast_sub hi']
  rw [show (n : ℤ) - (i : ℤ) - (n : ℤ) = -(i : ℤ) by omega,
    show n - (n-i) = i by omega]

private lemma diagonal_even (k j : ℕ) (hk : 3 ≤ k) :
    evenCell k (-(j : ℤ)) (-(j : ℤ)) = decide (j ≤ 1) := by
  unfold evenCell near
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

private lemma diagonal_odd (k j : ℕ) (hk : 1 ≤ k) :
    oddCell k (-(j : ℤ)) (-(j : ℤ)) = decide (2 ≤ j) := by
  unfold oddCell near
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true_eq_eq_false, Bool.or_eq_false_eq_eq_false_and_eq_false,
    Bool.and_eq_false_eq_eq_false_or_eq_false, decide_eq_true_eq,
    decide_eq_false_iff_not]
  omega

private lemma sum_even (m : ℕ) (hm : 2 ≤ m) :
    (∑ j ∈ Finset.range m, ((decide (j ≤ 1)).toNat : ℤ) * 10^j) = 11 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Finset.sum_range_succ, ih]
    simp [show ¬ m ≤ 1 by omega]

private lemma a_even (n : ℕ) (hn : 4 < n) (hp : n % 2 = 0) : a n = 11 := by
  let k := n/2
  have h : n = 2*k := by dsimp [k]; omega
  have hk : 3 ≤ k := by omega
  rw [digits_rev, h, (states k).1]
  simp only [diagonal_even k _ hk]
  exact sum_even _ (by omega)

private lemma sum_odd (m : ℕ) (hm : 2 ≤ m) :
    (∑ j ∈ Finset.range m, ((decide (2 ≤ j)).toNat : ℤ) * 10^j) * 9 = 10^m - 100 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    simp [hm]
    ring

private lemma a_odd_mul (n : ℕ) (hn : 4 < n) (hp : n % 2 = 1) :
    a n * 9 = 10^(n+1) - 100 := by
  let k := n/2
  have h : n = 2*k+1 := by dsimp [k]; omega
  have hk : 1 ≤ k := by omega
  rw [digits_rev, h, (states k).2]
  simp only [diagonal_odd k _ hk]
  exact sum_odd _ (by omega)

private lemma recurrent (n : ℕ) (hn : 8 < n) :
    a n = 101 * a (n-2) - 100 * a (n-4) := by
  by_cases hp : n % 2 = 0
  · rw [a_even n (by omega) hp, a_even (n-2) (by omega) (by omega),
      a_even (n-4) (by omega) (by omega)]
    norm_num
  · have h0 := a_odd_mul n (by omega) (by omega)
    have h2 := a_odd_mul (n-2) (by omega) (by omega)
    have h4 := a_odd_mul (n-4) (by omega) (by omega)
    rw [show n+1 = (n-4+1)+4 by omega, pow_add] at h0
    rw [show n-2+1 = (n-4+1)+2 by omega, pow_add] at h2
    norm_num at h0 h2
    omega

private def smallValue : ℕ → ℤ
  | 0 => 1
  | 1 => 10
  | 2 => 1
  | 3 => 1100
  | 4 => 1
  | 5 => 111100
  | 6 => 11
  | 7 => 11111100
  | _ => 11

private lemma small (n : ℕ) (hn : n ≤ 8) : a n = smallValue n := by
  interval_cases n <;> rw [digits_rev]
  all_goals
    first
    | rw [show state 65 0 = evenCell 0 from (states 0).1]
    | rw [show state 65 1 = oddCell 0 from (states 0).2]
    | rw [show state 65 2 = evenCell 1 from (states 1).1]
    | rw [show state 65 3 = oddCell 1 from (states 1).2]
    | rw [show state 65 4 = evenCell 2 from (states 2).1]
    | rw [show state 65 5 = oddCell 2 from (states 2).2]
    | rw [show state 65 6 = evenCell 3 from (states 3).1]
    | rw [show state 65 7 = oddCell 3 from (states 3).2]
    | rw [show state 65 8 = evenCell 4 from (states 4).1]
  all_goals decide

theorem OMA.solution : type_of% @OMA.S_oeis_a285643_c2.main := by
  refine ⟨?_, a_even, ?_, recurrent⟩
  · have h :
        mk a * ((1-X)*(1+X)*(1-10*X)*(1+10*X)) =
          mk a - C 101 * (mk a * X^2) + C 100 * (mk a * X^4) := by
      simp only [map_ofNat]
      ring
    rw [h]
    simp_rw [← map_ofNat (C : ℤ →+* ℤ⟦X⟧) 10, ← map_ofNat (C : ℤ →+* ℤ⟦X⟧) 100,
      ← map_ofNat (C : ℤ →+* ℤ⟦X⟧) 90, ← map_ofNat (C : ℤ →+* ℤ⟦X⟧) 1000]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one,
      coeff_X, coeff_X_pow, coeff_mk, coeff_C]
    by_cases hn : n ≤ 8
    · interval_cases n <;> norm_num [small, smallValue]
    · simp only [if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
        if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega),
        if_neg (show n ≠ 5 by omega), if_neg (show n ≠ 6 by omega),
        if_neg (show n ≠ 8 by omega), if_pos (show 2 ≤ n by omega),
        if_pos (show 4 ≤ n by omega), if_pos (show 3 ≤ n by omega),
        if_pos (show 5 ≤ n by omega), if_pos (show 6 ≤ n by omega),
        if_pos (show 8 ≤ n by omega), if_neg (show n-2 ≠ 0 by omega),
        if_neg (show n-3 ≠ 0 by omega), if_neg (show n-5 ≠ 0 by omega),
        if_neg (show n-6 ≠ 0 by omega), if_neg (show n-8 ≠ 0 by omega)]
      rw [recurrent n (by omega)]
      ring
  · intro n hn hp
    have h := a_odd_mul n hn hp
    have hq : (a n : ℚ) * 9 = 10^(n+1) - 100 := by exact_mod_cast h
    rw [pow_succ] at hq
    linarith
