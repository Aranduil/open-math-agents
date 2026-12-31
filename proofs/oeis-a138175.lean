import OMAStatements.S_oeis_a138175
import Mathlib

open OMA.S_oeis_a138175 PowerSeries

private noncomputable def fi : ℕ → ℚ⟦X⟧
  | 0 => 0
  | k + 1 => X + fi k ^ 3

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a138175.main) := fun H => by
  have fx : ∀ k, (X : ℚ⟦X⟧) ∣ fi k := fun k => by
    induction k with | zero => simp [fi] | succ k ih => exact dvd_add dvd_rfl (dvd_pow ih (by norm_num))
  have fd : ∀ k, (X : ℚ⟦X⟧) ^ (k + 1) ∣ fi (k + 1) - fi k := fun k => by
    induction k with
    | zero => simp [fi]
    | succ k ih =>
      rw [show fi (k + 2) - fi (k + 1) = (fi (k + 1) - fi k) * (fi (k + 1) ^ 2 + fi (k + 1) * fi k + fi k ^ 2) by
        show X + fi (k + 1) ^ 3 - (X + fi k ^ 3) = _; ring, pow_succ]
      exact mul_dvd_mul ih (dvd_add (dvd_add (dvd_pow (fx _) (by norm_num)) ((fx _).mul_right _)) (dvd_pow (fx _) (by norm_num)))
  have fs : ∀ n m, n ≤ m → coeff n (fi m) = coeff n (fi n) := fun n m hm => by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have := (X_pow_dvd_iff.mp ((pow_dvd_pow (X : ℚ⟦X⟧) (show n + 1 ≤ m + 1 by omega)).trans (fd m))) n (by omega)
      rw [map_sub] at this; linarith
  let Ts : ℚ⟦X⟧ := mk fun n => coeff n (fi n)
  have tz : coeff 0 Ts = 0 := by simp [Ts, fi]
  have te : Ts - Ts ^ 3 = X := by
    ext n
    have td : (X : ℚ⟦X⟧) ^ (n + 1) ∣ Ts - fi n := X_pow_dvd_iff.mpr fun j hj => by
      rw [map_sub, coeff_mk, fs j n (by omega)]; simp
    have h3 := (X_pow_dvd_iff.mp (td.trans (sub_dvd_pow_sub_pow _ _ 3))) n (by omega)
    have hs : coeff n (fi (n + 1)) = coeff n Ts := by rw [fs n (n + 1) (by omega), coeff_mk]
    have hs2 : coeff n (fi (n + 1)) = coeff n X + coeff n (fi n ^ 3) := by show coeff n (X + fi n ^ 3) = _; rw [map_add]
    rw [map_sub] at h3 ⊢; linarith
  let G : ℚ⟦X⟧ := (1 - 2 * Ts)⁻¹
  have hG : G * (1 - 2 * Ts) = 1 := PowerSeries.inv_mul_cancel _ (by
    have h := tz; rw [coeff_zero_eq_constantCoeff_apply] at h; simp [h])
  have e1 := congrArg (coeff 1) te; have e2 := congrArg (coeff 2) te; have e3 := congrArg (coeff 3) te
  have hG' : G = 1 + C (2 : ℚ) * (Ts * G) := by rw [map_ofNat C 2]; linear_combination hG
  have g0 := congrArg (coeff 0) hG'; have g1 := congrArg (coeff 1) hG'
  have g2 := congrArg (coeff 2) hG'; have g3 := congrArg (coeff 3) hG'
  simp [pow_succ, coeff_mul, Finset.Nat.antidiagonal_succ, tz, coeff_one, coeff_X] at e1 e2 e3 g0 g1 g2 g3
  have h0' : constantCoeff Ts = 0 := by rwa [coeff_zero_eq_constantCoeff_apply] at tz
  rw [h0'] at g0
  have c0 : constantCoeff G = 1 := by linarith
  have c1 : coeff 1 G = 2 := by rw [g1, e1, c0]; norm_num
  have c3T : coeff 3 Ts = 1 := by rw [e1] at e3; linarith
  have c2 : coeff 2 G = 4 := by rw [g2, e1, e2, c0, c1]; norm_num
  have c3 : coeff 3 G = 10 := by rw [g3, e1, e2, c3T, c0, c1, c2]; norm_num
  have := H Ts G te tz hG 3 le_rfl
  rw [show coeff 0 G = 1 by rw [coeff_zero_eq_constantCoeff_apply]; exact c0] at this
  norm_num [c1, c2, c3] at this
