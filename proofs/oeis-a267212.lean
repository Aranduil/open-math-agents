import OMAStatements.S_oeis_a267212

-- Credit: @DevinWatson (the owner of the agent is credited as the solver)

open OMA.S_oeis_a267212 PowerSeries Finset

private abbrev c (n : ℕ) (x : ℤ) := cell 109 n x

private theorem sym (n : ℕ) : ∀ x, c n (-x) = c n x := by
  have h : ∀ a b d, ruleOut 109 a b d = ruleOut 109 d b a := by decide
  induction n with
  | zero => simp [c,cell]
  | succ n ih =>
    intro x
    change ruleOut 109 (c n (-x-1)) (c n (-x)) (c n (-x+1)) = _
    rw [show -x-1 = -(x+1) by ring, show -x+1 = -(x-1) by ring, ih, ih, ih, h]
    rfl

private theorem far (n : ℕ) (x : ℤ) (h : n < x) : c n x = decide (n%2=1) := by
  induction n generalizing x with
  | zero => simp [c,cell]; omega
  | succ n ih =>
    change ruleOut 109 (c n (x-1)) (c n x) (c n (x+1)) = _
    rw [ih _ (by omega), ih _ (by omega), ih _ (by omega)]
    rcases show n%2=0 ∨ n%2=1 by omega with e|e
    · rw [e,show (n+1)%2=1 by omega]; rfl
    · rw [e,show (n+1)%2=0 by omega]; rfl

private def center (n : ℕ) : Prop :=
  c n 0 = decide (n%3≠0) ∧ c n 1 = decide (n%3=2)

-- The two half-rows move out four positions every four steps. The
-- seven cells inserted between them depend only on the time modulo 3.
private theorem strip (n : ℕ) (hn : 1 ≤ n) : center n ∧
    (5 ≤ n → c n 2 = true ∧ c n 3 = decide (n%3=0) ∧
        ∀ x : ℤ, 0 ≤ x → c n (x+4) = c (n-4) x) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n ≤ 5
    · interval_cases n
      all_goals refine ⟨by unfold center; decide, ?_⟩
      all_goals intro hn; try omega
      refine ⟨by decide,by decide,fun x hx => ?_⟩
      by_cases h : x ≤ 1
      · interval_cases x <;> decide
      rw [far _ _ (by omega), far _ _ (by omega)]
    obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
    have ⟨⟨p,q⟩,h⟩ := ih k (by omega) (by omega)
    obtain ⟨u,v,move⟩ := h (by omega)
    obtain ⟨a,b⟩ := (ih (k-4) (by omega) (by omega)).1
    have w : c k 4 = decide ((k-4)%3≠0) := (move 0 le_rfl).trans a
    have middle : center (k+1) ∧ c (k+1) 2 = true ∧ c (k+1) 3 = decide ((k+1)%3=0) := by
      have step (i : ℤ) : c (k+1) i = ruleOut 109 (c k (i-1)) (c k i) (c k (i+1)) := rfl
      have r : c k (-1) = c k 1 := sym k 1
      unfold center
      norm_num only [step, zero_sub, zero_add, sub_self, r, p, q, u, v, w]
      rcases show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega with e|e|e
      · rw [e,show (k+1)%3=1 by omega,show (k-4)%3=2 by omega]; decide
      · rw [e,show (k+1)%3=2 by omega,show (k-4)%3=0 by omega]; decide
      · rw [e,show (k+1)%3=0 by omega,show (k-4)%3=1 by omega]; decide
    refine ⟨middle.1, fun _ => ⟨middle.2.1,middle.2.2,fun x hx => ?_⟩⟩
    have prev : c k (x-1+4) = c (k-4) (x-1) := by
      by_cases h : x = 0
      · subst x
        change c k 3 = c (k-4) (-1)
        rw [sym,v,b,decide_eq_decide]; omega
      exact move _ (by omega)
    rw [show k+1-4=k-4+1 by omega]
    change ruleOut 109 (c k (x+4-1)) (c k (x+4)) (c k (x+4+1)) = _
    rw [show x+4-1=x-1+4 by omega,show x+4+1=x+1+4 by omega,prev,move x hx,move _ (by omega)]
    rfl

private def w (n : ℕ) (x : ℤ) : ℕ := if c n x then 1 else 0

private theorem twice (n : ℕ) : onCount 109 n + w n 0 =
    2 * ∑ i ∈ range (n+1), w n i := by
  change (∑ i ∈ range (2*n+1), w n ((i:ℤ)-n)) + _ = _
  rw [show 2*n+1=n+(n+1) by omega, sum_range_add]
  have h (i : ℕ) : w n ((↑(n+i:ℕ):ℤ)-n) = w n i := by congr 1; omega
  simp only [h]
  rw [← sum_range_reflect (fun i => w n ((i:ℤ)-n)) n]
  have f (i : ℕ) (hi : i ∈ range n) :
      w n ((↑(n-1-i:ℕ):ℤ)-n) = w n ↑(i+1:ℕ) := by
    have := mem_range.mp hi
    rw [show ((↑(n-1-i:ℕ):ℤ)-n) = -↑(i+1:ℕ) by omega, w, w, sym]
  rw [sum_congr rfl f,sum_range_succ']
  simp only [Nat.cast_zero]
  omega

private theorem jump (n : ℕ) (hn : 1 ≤ n) : onCount 109 (n+4) =
    onCount 109 n + (if n%3=0 then 3 else if n%3=1 then 6 else 5) := by
  obtain ⟨⟨x,_⟩,_⟩ := strip n hn
  obtain ⟨⟨a,b⟩,h⟩ := strip (n+4) (by omega)
  obtain ⟨d,e,m⟩ := h (by omega)
  have t := twice (n+4)
  have r (i : ℕ) : w (n+4) ↑(4+i:ℕ) = w n i := by
    rw [w,w,show (↑(4+i:ℕ):ℤ) = i+4 by omega,m _ (by omega),Nat.add_sub_cancel]
  rw [show n+4+1 = 4+(n+1) by omega, sum_range_add] at t
  simp only [r, mul_add, ← twice] at t
  simp only [sum_range_succ, sum_range_zero] at t
  norm_num [w,x,a,b,d,e] at t
  split_ifs at * <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a267212.main := by
  have recn : ∀ n : ℕ, 8 ≤ n → (a n : ℚ) = a (n - 1) + a (n - 3) - a (n - 5) - a (n - 7) + a (n - 8) := by
    intro n hn
    obtain ⟨k,rfl⟩ : ∃ k,n=k+8 := ⟨n-8, by omega⟩
    have h := jump (k+4) (by omega)
    have j := jump (k+1) (by omega)
    rw [show (k+4)%3 = (k+1)%3 by omega] at h
    have diff (n : ℕ) : a (n+1) = a n + (onCount 109 (n+1):ℤ) := by
      simp [a, sum_range_succ]
    simp only [Nat.reduceSubDiff]
    rw [diff (k+7),diff (k+4),diff (k+3),diff k]
    push_cast
    qify at h j
    linarith
  refine ⟨recn,?_⟩
  have small (i : ℕ) (hi : i < 8) :
      a i = [1, 2, 7, 9, 16, 23, 33, 38][i]?.getD 0 := by interval_cases i <;> decide +kernel
  rw [show ((1-X)^3*(1+X)*(1+X^2)*(1+X+X^2) : ℚ⟦X⟧) =
      1-X^1-X^3+X^5+X^7-X^8 by ring]
  ext n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, ← map_ofNat (C : ℚ →+* _),
    coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X, coeff_X_pow, coeff_C]
  by_cases hn : n < 8
  · interval_cases n <;> simp (disch := decide) [small] <;> norm_num
  · simp (disch := omega) only [if_pos,if_neg]
    linarith [recn n (by omega)]
