import OMAStatements.S_oeis_a152933

open Nat OMA.S_oeis_a152933 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a152933.main := by
  let r := √(4525 : ℝ)
  have hs : r ^ 2 = 4525 := Real.sq_sqrt (by norm_num)
  have h0 : r ≠ 0 := by positivity
  have E (k : ℕ) : a (k + 1) = (9 + 594 / r) * ((67 + r) / 2) ^ k + (9 - 594 / r) * ((67 - r) / 2) ^ k := by
    norm_num [a, RR, SS, lamb, delt, dd, aa, bb, cc, lucR, fibR, fib_add_two]
    rw [show 2 * ((67 + r) * (1 / 2)) - 46 - 21 = r by ring]; field_simp; ring
  have R (k : ℕ) : a (k + 3) = 67 * a (k + 2) + 9 * a (k + 1) := by
    rw [E, E, E]
    linear_combination ((9 + 594 / r) * ((67 + r) / 2) ^ k + (9 - 594 / r) * ((67 - r) / 2) ^ k) / 4 * hs
  have a1 : a 1 = 18 := by rw [show 1 = 0 + 1 from rfl, E]; ring
  have a2 : a 2 = 1197 := by rw [show 2 = 1 + 1 from rfl, E]; field_simp; ring
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa using R k
  ring_nf
  ext (_ | _ | _ | m) <;>
    simp (disch := omega) [← map_ofNat C, coeff_mul_X_pow', coeff_X_pow, coeff_succ_mul_X,
      coeff_X, a1, a2, show a 0 = 0 from if_pos rfl] <;> try norm_num
  linarith [R m]
