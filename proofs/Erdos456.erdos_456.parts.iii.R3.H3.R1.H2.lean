import OMAReductions.R_Erdos456_erdos_456_parts_iii_R3_H3_R1

open Finset

lemma mod_count_error (X d b : ℕ) (hd : 0 < d) :
    |(((Ioc X (2*X)).filter fun n => n ≡ b [MOD d]).card : ℝ) - (X:ℝ)/d| ≤ 1 := by
  suffices h : |(((Ioc X (2*X)).filter fun n => n ≡ b [MOD d]).card : ℚ) - (X:ℚ)/d| ≤ 1 by
    have hc := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hc
    exact hc
  let a := ((X:ℚ) - b) / d
  let z := (2*(X:ℚ) - b) / d
  have hab : a ≤ z := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hh : (X:ℚ)/d = z - a := by unfold z a; rw [← sub_div]; ring
  have he := Nat.Ioc_filter_modEq_card X (2*X) hd b
  push_cast at he
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hab))] at he
  rw [← Int.cast_natCast (R := ℚ), he, Int.cast_sub, hh, abs_le]
  change -1 ≤ (⌊z⌋:ℚ) - ⌊a⌋ - (z-a) ∧ (⌊z⌋:ℚ) - ⌊a⌋ - (z-a) ≤ 1
  constructor <;> linarith [Int.floor_le a, Int.floor_le z, Int.lt_floor_add_one a, Int.lt_floor_add_one z]

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_iii_R3_H3_R1.H2 := by
  intro X D v
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h := mul_le_mul_of_nonneg_right (mod_count_error X d b (mem_Icc.mp hd).1)
    (abs_nonneg (v d b))
  rw [← abs_mul, one_mul] at h
  linarith only [(abs_le.mp h).2, show (X:ℝ) * (v d b / d) = X / (d:ℝ) * v d b by ring]
