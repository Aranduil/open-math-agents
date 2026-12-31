import OMAStatements.S_oeis_a267526
open OMA.S_oeis_a267526 PowerSeries Finset

-- The left part of each row alternates. Its contribution is a geometric sum
-- with ratio 100. The right part is either a string of ones or all zeros.
lemma localRule (l c r : Bool) :
    (141 : ℕ).testBit (4*l.toNat+2*c.toNat+r.toNat) ↔ (¬ l ∧ ¬ r) ∨ (c ∧ r) := by
  decide +revert

lemma pat (n : ℕ) : ∀ i : ℤ, state 141 n i ↔
    (i < -(n:ℤ) ∧ 0 < n) ∨ i = 0 ∨ (2-(n:ℤ) ≤ i ∧ i ≤ 0 ∧ i%2 = 0) ∨ (1 < i ∧ 0 < n) := by
  induction n with
  | zero => intro i; simp [state]; omega
  | succ n ih =>
    intro i
    simp only [state, step, localRule, ih, Nat.cast_succ]
    omega

def alt (k : ℕ) := ∑ i ∈ range k, if i%2 = 0 then 10^i else 0

lemma af (k : ℕ) : (alt k : ℚ) = (100 ^ ((k+1)/2) - 1) / 99 := by
  induction k using Nat.twoStepInduction with
  | zero | one => norm_num [alt]
  | more k ih _ =>
    have h : alt (k+2) = 1 + 100 * alt k := by
      rw [alt, Nat.add_comm k, sum_range_add, alt, mul_sum]
      congr 1
      refine sum_congr rfl λ i _ ↦ ?_
      rw [pow_add]
      split_ifs <;> first | omega | ring
    rw [h, Nat.cast_add, Nat.cast_mul, ih,
      show (k+2+1)/2 = (k+1)/2+1 by omega, pow_succ]
    norm_num
    ring

lemma geom (k : ℕ) : ((∑ i ∈ range k, 10^i : ℕ) : ℚ) = (10^k-1)/9 := by
  push_cast
  linarith [geom_sum_mul (10:ℚ) k]

lemma digit (n i : ℕ) (hn : 1 < n) (h : i < 2*n+1) :
    (state 141 n ((n:ℤ)-i)).toNat * 10^i = if i+1<n ∨ (n ≤ i ∧ i+2 ≤ 2*n ∧ (i-n)%2=0) then 10^i else 0 := by
  split
  · rw [(pat n _).2 (by omega)]
    simp
  · have u : ¬state 141 n ((n:ℤ)-i) := by rw [pat]; omega
    simp [Bool.eq_false_iff.mpr u]

lemma rows (n : ℕ) (hn : 1 < n) :
    a n = (∑ i ∈ range (n-1), 10^i) + 10^n * alt (n-1) := by
  rw [a, rowDigits, show 2*n+1=n+(n+1) by omega, sum_range_add]
  congr 1
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [sum_range_succ, digit _ _ hn (by omega), if_neg (by omega), add_zero, Nat.add_sub_cancel]
    refine sum_congr rfl λ i h ↦ ?_
    have := mem_range.mp h
    rw [digit _ _ hn (by omega), if_pos (by omega)]
  · rw [show n+1=n-1+2 by omega, sum_range_add, alt, mul_sum]
    rw [sum_eq_zero (s:=range 2) (by
      intro i h
      have := mem_range.mp h
      rw [digit _ _ hn (by omega), if_neg (by omega)]), add_zero]
    refine sum_congr rfl λ i h ↦ ?_
    have := mem_range.mp h
    rw [digit _ _ hn (by omega), pow_add]
    split_ifs <;> first | omega | ring

lemma form (n : ℕ) (h : 1 < n) : (a n : ℚ) =
    10 ^ n * (100 ^ (n/2) - 1) / 99 + (10 ^ (n-1) - 1) / 9 := by
  rw [rows n h, Nat.cast_add, Nat.cast_mul, geom, af, Nat.sub_add_cancel (by omega)]
  push_cast
  ring

lemma recu (n : ℕ) (h : 5 < n) : (a n : ℤ) = 11 * a (n - 1) + 9990 * a (n - 2) - 110000 * a (n - 3) + 100000 * a (n - 4) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h
  qify
  have t (j : ℕ) (h : 2 ≤ j) : (k+j)/2=(k+(j-2))/2+1 := by omega
  simp (disch := omega) only [form, Nat.add_sub_assoc, t, pow_succ]
  ring

set_option maxHeartbeats 1800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267526.main := by
  refine ⟨recu, ?_, form⟩
  rw [A,eq_mul_inv_iff_mul_eq (by simp)]
  ring_nf
  ext n
  by_cases h : n < 6
  · interval_cases n <;>
      simp (disch := decide) [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,
        show a 0=1 by decide +kernel,show a 1=10 by decide +kernel,form] <;> norm_num
  obtain _|n := n
  · omega
  have r := recu (n+1) (by omega)
  qify at r
  rw [Nat.add_sub_cancel,show n+1-2=n-1 by omega,show n+1-3=n-2 by omega,show n+1-4=n-3 by omega] at r
  simp (disch := omega) [coeff_succ_mul_X,← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,if_pos,if_neg]
  linear_combination r
