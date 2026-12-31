import OMAStatements.S_oeis_a267154

open OMA.S_oeis_a267154 PowerSeries Finset

private theorem outside (n : ℕ) (x : ℤ) (h : n < x ∨ x < -(n:ℤ)) :
    state 107 n x = decide (n%2=1) := by
  induction n generalizing x with
  | zero =>
    simp only [state,decide_eq_decide]
    omega
  | succ n ih =>
    rw [state, step, ih (x-1) (by omega), ih x (by omega), ih (x+1) (by omega)]
    rcases show n%2=0 ∨ n%2=1 by omega with h|h
    · rw [h, show (n+1)%2=1 by omega]; rfl
    · rw [h, show (n+1)%2=0 by omega]; rfl

-- Check the initial rows one transition at a time. Column zero of the
-- binary expansion is the rightmost cell.
private def row (n : ℕ) (x : ℤ) : Bool :=
  if n < x ∨ x < -(n:ℤ) then decide (n%2=1)
  else (([1,4,11,110,119,1978,475,32510,1799,523002,6939,8388350,1799] : List ℕ)[n]?.getD 0).testBit
    (n-x).toNat

private theorem table (n : ℕ) (hn : n ≤ 12) (x : ℤ) :
    state 107 n x = row n x := by
  have trans : ∀ j : Fin 12, ∀ i : Fin 25,
      let t := j.val
      let k := (i.val:ℤ)-12
      step 107 (row t) k = row (t+1) k := by decide +kernel
  induction n generalizing x with
  | zero =>
    by_cases h : x=0
    · subst x; rfl
    rw [outside _ _ (by omega),row, if_pos (by omega)]
  | succ n ih =>
    by_cases h : (↑(n+1:ℕ):ℤ) < x ∨ x < -↑(n+1:ℕ)
    · rw [outside _ _ h,row,if_pos h]
    have e := trans ⟨n,by omega⟩ ⟨(x+12).toNat,by omega⟩
    dsimp only at e
    rw [show (↑(x+12).toNat:ℤ)-12=x by omega] at e
    rw [state,funext (ih (by omega))]
    exact e

-- From time seven onwards each four steps shift the whole configuration
-- four places to the right. The eight new leftmost cells show the background.
private theorem slide (n : ℕ) (x : ℤ) (h : 7 ≤ n) :
    state 107 (n+4) x = state 107 n (x-4) := by
  induction n, h using Nat.le_induction generalizing x with
  | base =>
    by_cases h : 11 < x ∨ x < -11
    · rw [outside _ _ (by omega), outside 7 _ (by omega)]
    have hx : -11 ≤ x := by omega
    have hy : x ≤ 11 := by omega
    rw [table _ (by omega), table 7 (by omega)]
    interval_cases x <;> decide +kernel
  | succ n _ ih =>
    change step 107 (state 107 (n+4)) x = step 107 (state 107 n) (x-4)
    simp only [step, ih, show x-1-4=x-4-1 by omega, show x+1-4=x-4+1 by omega]

private theorem jump (n : ℕ) (h : 7 ≤ n) :
    a (n+4) = a n + 255*(decide (n%2=1)).toNat*2^(2*n+1) := by
  unfold a rowValue
  rw [show 2*(n+4)+1=2*n+1+8 by omega, sum_range_add]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [slide _ _ h, show (↑(n+4:ℕ):ℤ)-i-4=(n:ℤ)-i by omega]
  · have e (i : ℕ) : state 107 (n+4) ((↑(n+4:ℕ):ℤ)-↑(2*n+1+i:ℕ)) =
        decide (n%2=1) := by rw [slide _ _ h, outside _ _ (by omega)]
    simp only [e, pow_add (2:ℕ) (2*n+1), sum_range_succ, range_zero, sum_empty]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a267154.main := by
  have recn : ∀ n : ℕ, 12 < n → (a n : ℤ) = 16 * a (n - 2) + a (n - 4) - 16 * a (n - 6) := by
    intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n=k+13 := ⟨n-13,by omega⟩
    have t := jump (k+9) (by omega)
    have u := jump (k+7) (by omega)
    rw [show (k+9)%2=(k+7)%2 by omega] at t
    simp only [Nat.reduceSubDiff]
    rw [show 2*(k+9)+1=2*(k+7)+1+4 by omega, pow_add] at t
    rw [show k+9+4=k+13 by rfl] at t
    rw [show k+7+4=k+11 by rfl] at u
    rw [t,u]
    push_cast
    ring
  refine ⟨recn,?_⟩
  have small (i : ℕ) (hi : i < 13) :
      a i = [1, 4, 11, 110, 119, 1978, 475, 32510, 1799, 523002, 6939, 8388350, 1799][i]?.getD 0 := by
    rw [a,funext (table i (by omega))]
    interval_cases i <;> decide +kernel
  rw [eq_mul_inv_iff_mul_eq (by simp [map_ofNat]),
    show ((1-X)*(1+X)*(1-4*X)*(1+4*X)*(1+X^2) : ℚ⟦X⟧) =
      1-16*X^2-X^4+16*X^6 by ring]
  ext n
  simp only [A, mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub,
    ← map_ofNat (C : ℚ →+* _), coeff_mul_X_pow', coeff_mul_C, coeff_mk, coeff_one, coeff_C, coeff_C_mul, coeff_X]
  by_cases h : n < 13
  · interval_cases n <;> simp (disch := decide) [small] <;> norm_num
  · simp (disch := omega) only [if_pos,if_neg]
    have e := recn n (by omega)
    qify at e
    linarith
