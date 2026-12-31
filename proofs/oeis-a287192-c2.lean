import OMAStatements.S_oeis_a287192_c2

open OMA.S_oeis_a287192_c2
open PowerSeries

private def diamond (r x y : ℤ) : Bool :=
  decide (x+y ≤ r ∧ x-y ≤ r ∧ y-x ≤ r ∧ -x-y ≤ r)

private def pat (r : ℤ) (hole inv : Bool) (x y : ℤ) : Bool :=
  Bool.xor (diamond r x y && !(hole && diamond 0 x y)) inv

private def clip (x : ℤ) : ℤ :=
  if x < -4 then -4 else if 4 < x then 4 else x

private theorem clip_bounds (x : ℤ) : -4 ≤ clip x ∧ clip x ≤ 4 := by
  unfold clip
  split_ifs <;> omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem diamond_clip (r x y u v : ℤ) (hr : r ≤ 2)
    (hu : -1 ≤ u ∧ u ≤ 1) (hv : -1 ≤ v ∧ v ≤ 1) :
    diamond r (clip x + u) (clip y + v) = diamond r (x + u) (y + v) := by
  unfold diamond
  apply decide_eq_decide.mpr
  unfold clip
  split_ifs <;> omega

private theorem transit (r s : ℤ) (b c d e : Bool) (hr : r ≤ 2) (hs : s ≤ 2)
    (h : ∀ i j : Fin 9,
      step (pat r b c) ((i.val : ℤ)-4) ((j.val : ℤ)-4) =
        pat s d e ((i.val : ℤ)-4) ((j.val : ℤ)-4)) :
    step (pat r b c) = pat s d e := by
  funext x y
  have hx := clip_bounds x
  have hy := clip_bounds y
  let i : Fin 9 := ⟨(clip x + 4).toNat, by omega⟩
  let j : Fin 9 := ⟨(clip y + 4).toNat, by omega⟩
  have hi : (i.val : ℤ)-4 = clip x := by dsimp [i]; omega
  have hj : (j.val : ℤ)-4 = clip y := by dsimp [j]; omega
  have hc (u v : ℤ) (hu : -1 ≤ u ∧ u ≤ 1) (hv : -1 ≤ v ∧ v ≤ 1) :
      pat r b c (clip x + u) (clip y + v) = pat r b c (x + u) (y + v) := by
    simp only [pat, diamond_clip r x y u v hr hu hv,
      diamond_clip 0 x y u v (by decide) hu hv]
  have h' := h i j
  rw [hi, hj] at h'
  have hc' (t : ℤ) : t - 1 = t + (-1) := by omega
  simp only [step, hc'] at h' ⊢
  have h00 := hc 0 0 (by decide) (by decide)
  have h10 := hc 1 0 (by decide) (by decide)
  have hm0 := hc (-1) 0 (by decide) (by decide)
  have h01 := hc 0 1 (by decide) (by decide)
  have h0m := hc 0 (-1) (by decide) (by decide)
  simp only [add_zero] at h00 h10 hm0 h01 h0m
  have hss : pat s d e (clip x) (clip y) = pat s d e x y := by
    have hso := diamond_clip s x y 0 0 hs (by decide) (by decide)
    have hzo := diamond_clip 0 x y 0 0 (by decide) (by decide) (by decide)
    simp only [add_zero] at hso hzo
    simp only [pat, hso, hzo]
  rwa [h00, h10, hm0, h01, h0m, hss] at h'

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem t01 : step (pat 0 false false) = pat 0 false true :=
  transit 0 0 false false false true (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem t12 : step (pat 0 false true) = pat 1 true false :=
  transit 0 1 false true true false (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem t23 : step (pat 1 true false) = pat 1 false true :=
  transit 1 1 true false false true (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem t34 : step (pat 1 false true) = pat 2 false false :=
  transit 1 2 false true false false (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem t43 : step (pat 2 false false) = pat 1 false true :=
  transit 2 1 false false false true (by decide) (by decide) (by decide)

private theorem seed : state 0 = pat 0 false false := by
  funext x y
  simp [state, pat]
  rw [Bool.eq_iff_iff]
  simp only [diamond, Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem stages (n : ℕ) :
    state (n+3) = if (n+3)%2 = 0 then pat 2 false false else pat 1 false true := by
  induction n with
  | zero =>
    change step (step (step (state 0))) = pat 1 false true
    rw [seed, t01, t12, t23]
  | succ n ih =>
    change step (state (n+3)) = _
    rw [ih]
    by_cases h : (n+3)%2 = 0
    · have h' : (n+1+3)%2 ≠ 0 := by omega
      simpa [h, h'] using t43
    · have h' : (n+1+3)%2 = 0 := by omega
      simpa [h, h'] using t34

private theorem geo (n : ℕ) :
    (∑ i ∈ Finset.range n, 2^(n-i)) = 2 * (2^n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have he : ∑ i ∈ Finset.range n, 2^(n+1-i) =
        ∑ i ∈ Finset.range n, 2^(n-i)*2 := by
      apply Finset.sum_congr rfl
      intro i hi
      have := Finset.mem_range.mp hi
      rw [show n+1-i = n-i+1 by omega, pow_succ]
    rw [he, ← Finset.sum_mul, ih, pow_succ]
    have hp : 0 < (2:ℕ)^n := by positivity
    simp only [show n+1-n = 1 by omega, pow_one]
    omega

private theorem even_val (n : ℕ) (hn : 2 < n) (hp : n%2 = 0) : a n = 3 := by
  have h := stages (n-3)
  rw [show n-3+3 = n by omega, if_pos hp] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  unfold a
  rw [h, Finset.sum_range_succ, Finset.sum_range_succ]
  have hz : ∑ i ∈ Finset.range m,
      (pat 2 false false ((i:ℤ)-(m+1:ℕ)) ((i:ℤ)-(m+1:ℕ))).toNat *
        2^(m+1-i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have := Finset.mem_range.mp hi
    have hd : diamond 2 ((i:ℤ)-(m+1:ℕ)) ((i:ℤ)-(m+1:ℕ)) = false := by
      simp only [diamond, decide_eq_false_iff_not]
      omega
    simp only [pat, hd]
    simp
  rw [hz]
  norm_num [pat, diamond, Nat.cast_add]

private theorem odd_val (n : ℕ) (hn : 2 < n) (hp : n%2 = 1) :
    a n = 2*(2^n-1) := by
  have h := stages (n-3)
  rw [show n-3+3 = n by omega, if_neg (by omega)] at h
  unfold a
  rw [h, Finset.sum_range_succ, ← geo]
  have hh : ∑ i ∈ Finset.range n, (pat 1 false true ((i:ℤ)-n) ((i:ℤ)-n)).toNat *
      2^(n-i) = ∑ i ∈ Finset.range n, 2^(n-i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    have hd : diamond 1 ((i:ℤ)-n) ((i:ℤ)-n) = false := by
      simp only [diamond, decide_eq_false_iff_not]
      omega
    simp [pat, hd]
  rw [hh]
  simp [pat, diamond]

private theorem rec_val (n : ℕ) (hn : 6 < n) :
    (a n : ℤ) = 5 * a (n-2) - 4 * a (n-4) := by
  by_cases h : n%2 = 0
  · rw [even_val n (by omega) h, even_val (n-2) (by omega) (by omega),
      even_val (n-4) (by omega) (by omega)]
    norm_num
  · rw [odd_val n (by omega) (by omega), odd_val (n-2) (by omega) (by omega),
      odd_val (n-4) (by omega) (by omega)]
    have hpow (k : ℕ) : 1 ≤ (2:ℕ)^k := by
      have : 0 < (2:ℕ)^k := by positivity
      omega
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (hpow _), Nat.cast_pow, Nat.cast_one]
    rw [show n = (n-4)+4 by omega, show (n-4+4-2) = (n-4)+2 by omega,
      show (n-4+4-4) = n-4 by omega, pow_add, pow_add]
    ring

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a287192_c2.main := by
  refine ⟨?_, even_val, odd_val, rec_val⟩
  have hd : ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) : ℤ⟦X⟧) =
      1 - 5 * X^2 + 4 * X^4 := by ring
  rw [hd, mul_add, mul_sub, mul_one]
  simp only [← mul_assoc]
  ext n
  have c2 : (2 : ℤ⟦X⟧) = C (2 : ℤ) := by norm_num
  have c4 : (4 : ℤ⟦X⟧) = C (4 : ℤ) := by norm_num
  have c5 : (5 : ℤ⟦X⟧) = C (5 : ℤ) := by norm_num
  have c7 : (7 : ℤ⟦X⟧) = C (7 : ℤ) := by norm_num
  have c12 : (12 : ℤ⟦X⟧) = C (12 : ℤ) := by norm_num
  simp only [map_add, map_sub, c2, c4, c5, c7, c12, coeff_one, coeff_C_mul,
    coeff_C, coeff_X, coeff_X_pow, coeff_mul_X_pow', coeff_mul_C, coeff_mk]
  by_cases hn : 6 < n
  · rw [if_pos (show 2 ≤ n by omega), if_pos (show 4 ≤ n by omega), rec_val n hn]
    simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega,
      show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 6 by omega,
      show n-2 ≠ 0 by omega, show n-3 ≠ 0 by omega,
      show n-4 ≠ 0 by omega, show n-6 ≠ 0 by omega] <;> ring
  · interval_cases n <;> norm_num <;> decide
