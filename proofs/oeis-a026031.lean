import OMAStatements.S_oeis_a026031
import Mathlib
open PowerSeries OMA.S_oeis_a026031

noncomputable abbrev D := d⁄dX ℚ

private lemma radical_derivative (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a026031.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have ha := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 e.symm
  have h := radical_derivative S _ _ (sub_eq_of_eq_add' ha)
  have q : (4 - 40*X + 136*X^2 - 176*X^3 + 64*X^4)*D A +
      (40 - 288*X + 592*X^2 - 288*X^3)*A = 32*X^7 - 64*X^8 := by
    apply mul_left_cancel₀ (show (2*X - 1 : ℚ⟦X⟧) ≠ 0 from
      fun hz => by simpa using congrArg constantCoeff hz)
    simp [s, R, ← map_ofNat C] at h
    simp only [map_ofNat] at h
    linear_combination h
  have c := congrArg (coeff (k + 11)) q
  simp [add_mul, sub_mul, mul_assoc, ← map_ofNat C, coeff_X_pow_mul', coeff_derivative] at c ⊢
  linarith
