import OMAStatements.S_oeis_a267159

open OMA.S_oeis_a267159 PowerSeries Finset

private theorem advance (n : ℕ) (x : ℤ) :
    cell 107 (n+1) x = ruleOut 107 (cell 107 n (x-1)) (cell 107 n x) (cell 107 n (x+1)) := rfl

private theorem outside (n : ℕ) (x : ℤ) (h : n < x ∨ x < -(n:ℤ)) :
    cell 107 n x = decide (n%2=1) := by
  induction n generalizing x with
  | zero =>
    simp only [cell,decide_eq_decide]
    omega
  | succ n ih =>
    rw [advance, ih (x-1) (by omega), ih x (by omega), ih (x+1) (by omega)]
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
    cell 107 n x = row n x := by
  have trans : ∀ j : Fin 12, ∀ i : Fin 25,
      let t := j.val
      let k := (i.val:ℤ)-12
      ruleOut 107 (row t (k-1)) (row t k) (row t (k+1)) = row (t+1) k := by decide +kernel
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
    rw [advance,ih (by omega),ih (by omega),ih (by omega)]
    exact e

-- From time seven onwards each four steps shift the whole configuration
-- four places to the right. The eight new leftmost cells show the background.
private theorem slide (n : ℕ) (x : ℤ) (h : 7 ≤ n) :
    cell 107 (n+4) x = cell 107 n (x-4) := by
  induction n, h using Nat.le_induction generalizing x with
  | base =>
    by_cases h : 11 < x ∨ x < -11
    · rw [outside _ _ (by omega), outside 7 _ (by omega)]
    have hx : -11 ≤ x := by omega
    have hy : x ≤ 11 := by omega
    rw [table _ (by omega), table 7 (by omega)]
    interval_cases x <;> decide +kernel
  | succ n _ ih =>
    change ruleOut 107 (cell 107 (n+4) (x-1)) (cell 107 (n+4) x)
      (cell 107 (n+4) (x+1)) = cell 107 (n+1) (x-4)
    rw [advance n (x-4)]
    simp only [ih, show x-1-4=x-4-1 by omega, show x+1-4=x-4+1 by omega]

private theorem jump (n : ℕ) (h : 7 ≤ n) :
    onCount 107 (n+4) = (if n%2=1 then 8 else 0) + onCount 107 n := by
  unfold onCount
  rw [show 2*(n+4)+1=8+(2*n+1) by omega, sum_range_add]
  congr 1
  · have e (i : ℕ) (hi : i ∈ range 8) :
        cell 107 (n+4) ((i:ℤ)-↑(n+4:ℕ)) = decide (n%2=1) := by
      have := mem_range.mp hi
      rw [slide _ _ h, outside _ _ (by omega)]
    rw [sum_congr rfl (fun i hi => congrArg (fun b : Bool => if b then 1 else 0) (e i hi))]
    by_cases hn : n%2=1 <;> simp [hn]
  · refine sum_congr rfl fun i _ => ?_
    rw [slide _ _ h, show (↑(8+i:ℕ):ℤ)-↑(n+4:ℕ)-4=(i:ℤ)-n by omega]

theorem OMA.solution : type_of% @OMA.S_oeis_a267159.main := by
  have recn : ∀ n : ℕ, 13 ≤ n → (a n : ℚ) = a (n - 1) + a (n - 2) - a (n - 3) + a (n - 4) - a (n - 5) - a (n - 6) + a (n - 7) := by
    intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n=k+13 := ⟨n-13,by omega⟩
    have t := jump (k+9) (by omega)
    have u := jump (k+7) (by omega)
    rw [show (k+9)%2=(k+7)%2 by omega] at t
    simp only [Nat.reduceSubDiff]
    have diff (n : ℕ) : a (n+1) = a n + (onCount 107 (n+1):ℤ) := by
      simp only [a,sum_range_succ]
    rw [diff (k+12),diff (k+10),diff (k+8),diff (k+6)]
    push_cast
    qify at t u
    linarith
  refine ⟨recn,?_⟩
  have small (i : ℕ) (hi : i < 13) :
      a i = [1, 2, 5, 10, 16, 24, 31, 44, 50, 65, 73, 94, 100][i]?.getD 0 := by
    have aux (k : ℕ) (hk : k ∈ range (i+1)) :
        (onCount 107 k : ℤ) = ↑(∑ j ∈ range (2*k+1), if row k ((j:ℤ)-k) then 1 else 0 : ℕ) := by
      have := mem_range.mp hk
      simp only [onCount,table k (by omega)]
    rw [a,sum_congr rfl aux]
    interval_cases i <;> decide +kernel
  rw [show ((1-X)^3*(1+X)^2*(1+X^2) : ℚ⟦X⟧) =
      1-X^1-X^2+X^3-X^4+X^5+X^6-X^7 by ring]
  ext n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, ← map_ofNat (C : ℚ →+* _),
    coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X, coeff_X_pow, coeff_C]
  by_cases h : n < 13
  · interval_cases n <;> simp (disch := decide) [small] <;> norm_num
  · simp (disch := omega) only [if_pos,if_neg]
    have e := recn n (by omega)
    linarith
