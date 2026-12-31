import OMAStatements.S_oeis_a369435
import Mathlib

open PowerSeries OMA.S_oeis_a369435 in
theorem OMA.solution : type_of% @OMA.S_oeis_a369435.main := fun n => by
  unfold A a
  let u : ℚ⟦X⟧ := exp ℚ - 1
  let E : ℚ⟦X⟧ := (1 + (n : ℚ⟦X⟧) - (n : ℚ⟦X⟧) * exp ℚ)⁻¹
  have h : (1 - (n : ℚ⟦X⟧) * u) * E = 1 := by
    have := PowerSeries.mul_inv_cancel (1 + (n : ℚ⟦X⟧) - (n : ℚ⟦X⟧) * exp ℚ) (by simp)
    linear_combination this
  have hps : exp ℚ * E = 1 + ((n : ℚ⟦X⟧) + 1) * (u * E) := by linear_combination h
  have hls : (1 - 1 / ((n : LaurentSeries ℚ) - 1 / (u : LaurentSeries ℚ))) = ((1 + u * E : ℚ⟦X⟧) : LaurentSeries ℚ) := by
    have hU : (u : LaurentSeries ℚ) ≠ 0 :=
      (map_ne_zero_iff (HahnSeries.ofPowerSeries ℤ ℚ) HahnSeries.ofPowerSeries_injective).mpr fun h0 => by
        have := congrArg (coeff 1) h0; simp [u] at this
    have hL : (1 - (n : LaurentSeries ℚ) * (u : LaurentSeries ℚ)) * (E : LaurentSeries ℚ) = 1 := by
      have := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) h
      simp only [map_mul, map_sub, map_add, map_one, map_natCast] at this; exact this
    have hD : (1 - (n : LaurentSeries ℚ) * (u : LaurentSeries ℚ)) ≠ 0 := fun h0 => zero_ne_one (by rwa [h0, zero_mul] at hL)
    have hD' : (n : LaurentSeries ℚ) - 1 / (u : LaurentSeries ℚ) ≠ 0 := fun h0 => hD (by
      have : (n : LaurentSeries ℚ) = 1 / (u : LaurentSeries ℚ) := sub_eq_zero.mp h0
      rw [this]; field_simp; ring)
    have hD2 : (n : LaurentSeries ℚ) * (u : LaurentSeries ℚ) - 1 ≠ 0 := fun h0 => hD (by linear_combination -h0)
    simp only [map_mul, map_add, map_one]
    rw [eq_inv_of_mul_eq_one_right hL]; field_simp; ring
  rw [hls, LaurentSeries.coeff_coe_powerSeries, hps]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · rw [map_add, map_add, coeff_one, if_neg hn.ne', show ((n : ℚ⟦X⟧) + 1) = C ((n : ℚ) + 1) by simp, coeff_C_mul]; ring
