import OMAStatements.S_mo_322463

open OMA.S_mo_322463
open Complex Real

theorem OMA.solution : type_of% @OMA.S_mo_322463.main := by
  intro τ hτ
  have ht : τ ≠ 0 := by
    intro h
    simpa [h] using hτ
  have hshift : jacobiTheta (-(τ + 1) / τ) = jacobiTheta₂ (1 / 2) (-1 / τ) := by
    unfold jacobiTheta jacobiTheta₂
    apply tsum_congr
    intro n
    unfold jacobiTheta₂_term
    obtain ⟨k, hk⟩ := Int.even_mul_succ_self n
    have hk' : (n : ℂ) * ((n : ℂ) + 1) = (k : ℂ) + (k : ℂ) := by
      exact_mod_cast hk
    have he : (π : ℂ) * I * (n : ℂ)^2 * (-(τ + 1) / τ) =
      (2 * π * I * (n : ℂ) * (1 / 2) + π * I * (n : ℂ)^2 * (-1 / τ)) +
        ((-k : ℤ) : ℂ) * (2 * π * I) := by
      have hr : -(τ + 1) / τ = -1 / τ - 1 := by
        field_simp
        <;> ring
      rw [hr]
      push_cast
      linear_combination -(π:ℂ)*I*hk'
    rw [he, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hfe := jacobiTheta₂_functional_equation (τ / 2) τ
  have hz : τ / 2 / τ = (1 / 2 : ℂ) := by field_simp
  have hez : -(π : ℂ) * I * (τ / 2)^2 / τ = -(π * I * τ / 4) := by
    field_simp
    <;> ring
  rw [hz, hez, ← hshift] at hfe
  have hs := (hasSum_jacobiTheta₂_term (τ / 2) hτ).nat_add_neg_add_one
  have hs' := hs.mul_left (cexp (π * I * τ / 4))
  have hval : cexp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ =
      jacobiTheta (-(τ + 1) / τ) / (-I * τ) ^ (1 / 2 : ℂ) := by
    rw [hfe, ← mul_assoc, mul_left_comm (cexp _), ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    ring
  rw [hval] at hs'
  refine hs'.congr_fun fun n => ?_
  simp only [jacobiTheta₂_term, Int.cast_natCast, Int.cast_neg, Int.cast_add, Int.cast_one]
  rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
  push_cast
  rw [two_mul (cexp _)]
  congr 2 <;> ring
