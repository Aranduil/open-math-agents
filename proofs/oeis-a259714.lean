import OMAStatements.S_oeis_a259714
import Mathlib

open PowerSeries OMA.S_oeis_a259714

theorem OMA.solution : type_of% @OMA.S_oeis_a259714.main := by
  refine (and_iff_left_of_imp fun R => ?_).2 fun n h => ?_
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | _ | n) <;>
      simp [← map_ofNat (C : ℚ →+* _), coeff_mul_X_pow', coeff_X]
    all_goals first
      | (norm_num [a, Finset.sum_range_succ]; done)
      | (simp [R (n + 7) (by omega)]; ring)
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 7 := ⟨n - 7, by omega⟩
  rw [a, show p + 6 = 5 + (p + 1) by ring, Finset.sum_range_add]
  simp [Finset.sum_range_succ, a.eq_2 (p + 1), add_assoc, show ∀ i, 5 + (p + 1) - i = p + 6 - i by omega, show ∀ i, p + 6 - (5 + i) = p + 1 - i by omega]
