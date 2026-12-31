import OMAStatements.S_oeis_a267359

-- After the initial rows, shifting by one period appends a constant block.
open OMA.S_oeis_a267359 Finset PowerSeries

private theorem rule : ∀ l c r : Bool,
    ruleOut 125 l c r = (!r || (c && !l) || (!c && l)) := by decide

/-- Even rows are ON at `-(t - 6)` and on `-t .. -(t - 4)` (nonpositive positions only); odd rows
are OFF on `-(t - 2) .. -(t - 4)` and at `-t` (negative positions only). -/
private theorem pat (t : ℕ) : ∀ i : ℤ, cell 125 t i =
    decide ((t % 2 = 0 ∧ i ≤ 0 ∧ (-i = (t : ℤ) - 6 ∨ ((t : ℤ) - 4 ≤ -i ∧ -i ≤ (t : ℤ)))) ∨
      (t % 2 = 1 ∧ ¬ (i ≤ -1 ∧ (((t : ℤ) - 4 ≤ -i ∧ -i ≤ (t : ℤ) - 2) ∨ -i = (t : ℤ))))) := by
  induction t with
  | zero =>
    intro i
    show decide (i = 0) = _
    rw [Bool.eq_iff_iff]
    push_cast
    simp only [decide_eq_true_eq, true_and, false_and, or_false]
    omega
  | succ t ih =>
    intro i
    show ruleOut 125 (cell 125 t (i - 1)) (cell 125 t i) (cell 125 t (i + 1)) = _
    rw [rule, ih, ih, ih, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not]
    push_cast
    omega

lemma step (m : ℕ) : a (m+7) = 10000 * a (m+5) +
    ∑ k ∈ range 4, if m%2=0 then (10:ℤ)^(3-k) else 0 := by
  unfold a
  rw [show 2*(m+7)+1 = (2*(m+5)+1)+4 by omega,sum_range_add,mul_sum]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [show 2*(m+7)-j = 2*(m+5)-j+4 by omega,pow_add]
    suffices e : cell 125 (m+7) ((j:ℤ)-(m+7:ℕ)) = cell 125 (m+5) ((j:ℤ)-(m+5:ℕ)) by
      rw [e]; split <;> ring
    rw [pat,pat]
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega
  · refine sum_congr rfl fun k hk => ?_
    rw [show 2*(m+7)-(2*(m+5)+1+k) = 3-k by omega]
    refine if_congr ?_ rfl rfl
    rw [pat]
    simp only [decide_eq_true_eq]; omega

lemma recA (n : ℕ) : (a (n+9) : ℚ) = 10001*a (n+7) - 10000*a (n+5) := by
  have e := step (n+2)
  rw [show (n+2)%2=n%2 by omega] at e
  have f := step n
  qify at e f
  linear_combination e - f

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267359.main := by
  have init : a 0 = 1 ∧ a 1 = 11 ∧ a 2 = 11100 ∧ a 3 = 101111 ∧ a 4 = 111110000 ∧ a 5 = 1000111111 ∧ a 6 = 1111101000000 ∧ a 7 = 10001111111111 ∧ a 8 = 11111010000000000 := by
    simp only [a,pat]
    decide +kernel
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩ := init
  have h := recA
  generalize a = f at *
  constructor
  · intro n p
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' p
    simpa using h n
  ring_nf
  ext (_|_|_|_|_|_|_|_|_|n) <;>
    simp [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',coeff_X_pow_mul',coeff_one,v0,v1,v2,v3,v4,v5,v6,v7,v8] <;>
    try norm_num
  linear_combination h n
