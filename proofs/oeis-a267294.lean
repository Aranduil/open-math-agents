import OMAStatements.S_oeis_a267294

-- After the initial rows, shifting by one period appends a constant block.
open OMA.S_oeis_a267294 Finset PowerSeries

def liveDec (n : ℕ) (i : ℤ) : Bool :=
  match n with
  | 0 => decide (i = 0)
  | 1 => decide (i ≠ -1 ∧ i ≠ 0)
  | 2 => decide (i = -2 ∨ i = -1 ∨ i = 1)
  | 3 => decide (i ≠ -3 ∧ i ≠ 1)
  | 4 => decide (i = -4 ∨ i = -3 ∨ i = -2 ∨ i = 0 ∨ i = 1 ∨ i = 2)
  | 5 => decide (i ≠ -5 ∧ i ≠ -3 ∧ i ≠ 1)
  | 6 => decide (i = -6 ∨ i = -5 ∨ i = -3 ∨ i = -2 ∨ i = 0 ∨ i = 1 ∨ i = 2)
  | m + 7 =>
    let d := i + ((m + 7 : ℕ) : ℤ)
    if m % 4 = 0 then decide (d ≠ 0 ∧ d ≠ 8)
    else if m % 4 = 1 then decide (d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 8 ∨ d = 9 ∨ d = 10)
    else if m % 4 = 2 then decide (d ≠ 0 ∧ d ≠ 2 ∧ d ≠ 8 ∧ d ≠ 10)
    else decide (d = 0 ∨ d = 1 ∨ d = 3 ∨ d = 4 ∨ d = 8 ∨ d = 9 ∨ d = 11 ∨ d = 12)

lemma rule121_table (l c r : Bool) :
    ruleOut 121 l c r = true ↔
      ((¬l = true) ∧ (c = true ↔ r = true)) ∨
      (l = true ∧ ¬(c = true ∧ r = true)) := by
  cases l <;> cases c <;> cases r <;> decide

set_option maxHeartbeats 2000000 in
lemma pat (t : ℕ) (i : ℤ) : cell 121 t i = liveDec t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [cell,ih]
    rw [Bool.eq_iff_iff,rule121_table]
    match t with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [liveDec] <;> omega
    | m+7 =>
      change _ ↔ liveDec (m+1+7) i = true
      simp only [liveDec]
      split_ifs <;> simp only [decide_eq_true_eq] <;> omega

lemma step (m : ℕ) : a (m+11) = 256 * a (m+7) +
    ∑ k ∈ range 8, if m%2=0 then (2:ℤ)^(7-k) else 0 := by
  unfold a
  rw [show 2*(m+11)+1 = (2*(m+7)+1)+8 by omega,sum_range_add,mul_sum]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [show 2*(m+11)-j = 2*(m+7)-j+8 by omega,pow_add]
    suffices e : cell 121 (m+11) ((j:ℤ)-(m+11:ℕ)) = cell 121 (m+7) ((j:ℤ)-(m+7:ℕ)) by
      rw [e]; split <;> ring
    rw [pat,pat]
    change liveDec (m+4+7) _ = liveDec (m+7) _
    simp only [liveDec]
    rw [Bool.eq_iff_iff]
    split_ifs <;> simp only [decide_eq_true_eq] <;> omega
  · refine sum_congr rfl fun k hk => ?_
    rw [show 2*(m+11)-(2*(m+7)+1+k) = 7-k by omega]
    refine if_congr ?_ rfl rfl
    rw [pat]
    change liveDec (m+4+7) _ = true ↔ _
    simp only [liveDec]
    split_ifs <;> simp only [decide_eq_true_eq] <;> omega

lemma recA (n : ℕ) : (a (n+13) : ℚ) = a (n+11) + 256*a (n+9) - 256*a (n+7) := by
  have e := step (n+2)
  rw [show (n+2)%2=n%2 by omega] at e
  have f := step n
  qify at e f
  linear_combination e - f

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267294.main := by
  have init : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 26 ∧ a 3 = 59 ∧ a 4 = 476 ∧ a 5 = 751 ∧ a 6 = 7024 ∧ a 7 = 16319 ∧ a 8 = 115136 ∧ a 9 = 195327 ∧ a 10 = 1776384 ∧ a 11 = 4177919 ∧ a 12 = 29474816 := by
    simp only [a,pat]
    decide +kernel
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12⟩ := init
  have h := recA
  generalize a = f at *
  constructor
  · intro n p
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' p
    simpa using h n
  ring_nf
  ext (_|_|_|_|_|_|_|_|_|_|_|_|_|n) <;>
    simp [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',coeff_X_pow_mul',coeff_one,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12] <;>
    try norm_num
  linear_combination h n
