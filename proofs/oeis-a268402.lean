import OMAStatements.S_oeis_a268402
import Mathlib
open PowerSeries
lemma implicit_deriv {S T V : ℚ⟦X⟧} (q : T = V*S) :
    2*S^2*V*d⁄dX ℚ T = (2*S^2*d⁄dX ℚ V + V*d⁄dX ℚ (S^2))*T := by
  rw [q];simp;ring

set_option maxHeartbeats 700000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a268402.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  -- Rationalize before raising to the fifth power.
  let B := 1+S-(S+5)*X
  have e : (1-S+(S-5)*X)*B = 4*X*(X^2+4*X-1) := by
    unfold B;linear_combination -(1-X)^2*h1
  have j : (S-1)*B = 4*X*(X-S) := by
    unfold B;linear_combination (1-X)*h1
  have w : 2*(X^2+4*X-1)^5*G = -((X-S)^5*X^3*(S-1+2*X)) := by
    apply mul_left_cancel₀ (pow_ne_zero 5 (mul_ne_zero
      (show (4 : ℚ⟦X⟧) ≠ 0 from ne_of_apply_ne constantCoeff (by simp [←map_ofNat C])) X_ne_zero))
    calc
      _ = (G*(2*(1-S+(S-5)*X)^5))*B^5 := by rw [show (G*(2*(1-S+(S-5)*X)^5))*B^5 = 2*((1-S+(S-5)*X)*B)^5*G by ring,e];ring
      _ = _ := by rw [h2];rw [show (4*X)^5*(-((X-S)^5*X^3*(S-1+2*X))) =
        -((4*X*(X-S))^5*X^3*(S-1+2*X)) by ring,←j];ring
  have hD : 2*(X^2+4*X-1)^5*G-(X^3-7*X^4+8*X^5+26*X^6-55*X^7+61*X^8-2*X^9) =
      (-X^3+5*X^4-2*X^5+2*X^6-45*X^7+9*X^8)*S := by
    rw [w]
    linear_combination X^3*(S^4-(3*X+1)*S^3+(X+1)*S^2+(10*X^3+2*X^2+X-1)*S-
      15*X^4+10*X^3-4*X^2-3*X+1)*h1
  have L := implicit_deriv hD
  simp [h1,z] at L
  have h : d⁄dX ℚ G * (-X + 13*X^2 - 57*X^3 + 89*X^4 - 71*X^5 + 391*X^6 - 739*X^7 - 45*X^8 + 36*X^9) + G * (3 - 26*X + 63*X^2 - 72*X^3 + 511*X^4 - 1874*X^5 + 2377*X^6 - 972*X^7 + 54*X^8) = -2*X^5 + 18*X^6 - 18*X^7 :=
    mul_left_cancel₀ (show (X^2*(-4*(X^2+4*X-1)^4) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (ne_of_apply_ne constantCoeff (by simp [←map_ofNat C]))) (by linear_combination L)
  have d1 := congrArg (d⁄dX ℚ) h
  have d2 := congrArg (d⁄dX ℚ) d1
  simp [z] at d1 d2
  have h : (d⁄dX ℚ) ((d⁄dX ℚ) (d⁄dX ℚ G)) * (-55*X^3 - 55*X^4 + 3135*X^5 - 7645*X^6 - 1980*X^7) + (d⁄dX ℚ) (d⁄dX ℚ G) * (893*X^2 - 1170*X^3 - 9317*X^4 + 1332*X^5 - 14274*X^6) + d⁄dX ℚ G * (-4766*X + 4064*X^2 + 10720*X^3 + 24654*X^4 - 21744*X^5) + G * (9270 + 332*X - 11032*X^2 - 9336*X^3 - 5076*X^4) = 0 :=
    mul_left_cancel₀ (show (1 - 10*X + 29*X^2 - 24*X^3 + 114*X^4 - 476*X^5 + 274*X^6 - 216*X^7 + 2061*X^8 - 810*X^9 + 81*X^10 : ℚ⟦X⟧) ≠ 0 from ne_of_apply_ne constantCoeff (by simp [←map_ofNat C])) (by linear_combination (3090 - 11272*X - 37450*X^2 + 12816*X^3 + 179694*X^4 + 774360*X^5 - 196182*X^6)*h + (-838*X + 856*X^2 + 18624*X^3 - 7192*X^4 - 37422*X^5 - 241488*X^6 + 54756*X^7)*d1 + (55*X^2 + 220*X^3 - 2365*X^4 + 880*X^5 + 1485*X^6 + 21780*X^7 - 4455*X^8)*d2)
  have h := congrArg (coeff (m+4)) h
  rcases m with _|_|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ←map_ofNat C] at h ⊢ <;>
  linarith
