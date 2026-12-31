import OMAStatements.S_oeis_a166697
import Mathlib

open OMA.S_oeis_a166697
open PowerSeries

namespace Pa166697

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
  obtain ⟨S, hS, hS0⟩ := sqrt_exists ((1 - (1 - 14 * X + 27 * X ^ 2 - 14 * X ^ 3 + X ^ 4)) * C (1 / 4)) (by simp)
  have hd : X ∣ (1 - 3 * X + X ^ 2 - S) := by simp [X_dvd_iff, hS0]
  obtain ⟨B, hB⟩ := hd
  have hW : constantCoeff (4 * (1 - X) : PowerSeries ℚ) ≠ 0 := by simp [nC]
  have hinv := PowerSeries.mul_inv_cancel (4 * (1 - X) : PowerSeries ℚ) hW
  refine ⟨S, B * (4 * (1 - X))⁻¹, ?_, hS0, ?_⟩
  · linear_combination hS - (1 - (1 - 14 * X + 27 * X ^ 2 - 14 * X ^ 3 + X ^ 4)) * h4
  · linear_combination (X * B) * hinv - hB

end Pa166697

-- Differentiate the defining square before substituting the relation for S.
theorem OMA.solution : type_of% @OMA.S_oeis_a166697.main := by
  refine ⟨Pa166697.exists_gf,?_⟩
  rintro S A ⟨sq,_,hA⟩ n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  let P : ℚ⟦X⟧ := 1-14*X+27*X^2-14*X^3+X^4
  have h := congrArg (coeff (k+5)) (show 2*P*d⁄dX ℚ S = d⁄dX ℚ P * S by
    unfold P; rw [← sq]; simp; ring)
  simp [← map_ofNat C,P,add_mul,sub_mul,mul_assoc,coeff_X_pow_mul',coeff_derivative] at h
  have e : S = 1-3*X+X^2 - 4*X*(1-X)*A := by linear_combination hA
  simp [e,← map_ofNat C,sub_mul,mul_assoc,add_mul,coeff_X_pow] at h ⊢
  by_cases p : k=0 <;> simp [p] at h ⊢ <;> linarith only [h]
