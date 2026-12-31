import OMAStatements.S_oeis_a160823
import Mathlib

open OMA.S_oeis_a160823
open PowerSeries

namespace Pa160823

theorem nC (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : PowerSeries ℚ) = C (OfNat.ofNat n : ℚ) :=
  (map_ofNat C n).symm

noncomputable def cat : PowerSeries ℚ := map (Nat.castRingHom ℚ) catalanSeries

theorem cat_eq : cat ^ 2 * X + 1 = cat := by
  have := congrArg (map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simpa [cat] using this

theorem h4 : (4 : PowerSeries ℚ) * C (1 / 4) = 1 := by
  rw [nC, ← map_mul]; norm_num

theorem sqrt_exists (u : PowerSeries ℚ) (hu : constantCoeff u = 0) :
    ∃ S : PowerSeries ℚ, S ^ 2 = 1 - 4 * u ∧ constantCoeff S = 1 := by
  have ha := HasSubst.of_constantCoeff_zero' hu
  have hc := congrArg (substAlgHom ha) cat_eq
  rw [map_add, map_mul, map_pow, map_one, substAlgHom_X] at hc
  refine ⟨1 - 2 * u * substAlgHom ha cat, ?_, ?_⟩
  · linear_combination (4 * u) * hc
  · simp [hu]

theorem exists_gf : ∃ S A, IsGF S A := by
  obtain ⟨S, hS, hS0⟩ := sqrt_exists ((1 - (1 - 2 * X - 5 * X ^ 2 + 6 * X ^ 3 + X ^ 4)) * C (1 / 4)) (by simp)
  have hS' : S ^ 2 = 1 - 2 * X - 5 * X ^ 2 + 6 * X ^ 3 + X ^ 4 := by linear_combination hS - (1 - (1 - 2 * X - 5 * X ^ 2 + 6 * X ^ 3 + X ^ 4)) * h4
  have h1 := congrArg (coeff 1) hS'
  rw [pow_two, coeff_mul] at h1
  simp [Finset.Nat.antidiagonal_succ, hS0, coeff_X, coeff_one, nC, coeff_C_mul, coeff_X_pow] at h1
  have hd : X ^ 2 ∣ (1 - X - X ^ 2 - S) := by
    rw [X_pow_dvd_iff]
    intro m hm
    interval_cases m
    · simp [hS0]
    · simp [coeff_X, coeff_one]
      linarith
  obtain ⟨B, hB⟩ := hd
  have hW : constantCoeff (2 * (1 - X) : PowerSeries ℚ) ≠ 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, constantCoeff_X, constantCoeff_one,
      map_ofNat]
    norm_num
  have hinv := PowerSeries.mul_inv_cancel (2 * (1 - X) : PowerSeries ℚ) hW
  refine ⟨S, B * (2 * (1 - X))⁻¹, hS', hS0, ?_⟩
  linear_combination (X ^ 2 * B) * hinv - hB

end Pa160823

-- Differentiate the defining square before substituting the relation for S.
theorem OMA.solution : type_of% @OMA.S_oeis_a160823.main := by
  refine ⟨Pa160823.exists_gf,?_⟩
  rintro S A ⟨sq,_,hA⟩ n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  let P : ℚ⟦X⟧ := 1-2*X-5*X^2+6*X^3+X^4
  have h := congrArg (coeff (k+6)) (show 2*P*d⁄dX ℚ S = d⁄dX ℚ P * S by
    unfold P; rw [← sq]; simp; ring)
  simp [← map_ofNat C,P,add_mul,sub_mul,mul_assoc,coeff_X_pow_mul',coeff_derivative] at h
  have e : S = 1-X-X^2 - 2*X^2*(1-X)*A := by linear_combination hA
  simp [e,← map_ofNat C,sub_mul,mul_assoc,add_mul,coeff_X,coeff_X_pow,coeff_X_pow_mul'] at h ⊢
  linarith only [h]
