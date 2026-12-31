import OMAStatements.S_oeis_a190160

-- Problem: A190160: Number of peakless Motzkin paths of length n containing no subwords of  type uh^ju or dh^jd (j>=1), where u=(1,1), h=(1,0), and d=(1,-1) (can be easily expressed using RNA secondary structure terminology).
-- Upstream: formal-conjectures statements/oeis-a190160.lean:0 (declaration OMA.S_oeis_a190160.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

open PowerSeries

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a190160.main :=
  fun | G, hG, m+9, _ => by
          have d := congr(d⁄dX ℚ $hG)
          simp [sq] at d
          let H := X*d⁄dX ℚ G
          have k : H - 5 * (X * H) + 8 * (X ^ 2 * H)
              - 2 * (X ^ 3 * H) - 8 * (X ^ 4 * H)
              + 6 * (X ^ 5 * H) + 9 * (X ^ 6 * H)
              - 15 * (X ^ 7 * H) + 7 * (X ^ 8 * H)
              -  (X ^ 9 * H) + 2 * G - 11 * (X * G) + 22 * (X ^ 2 * G)
              - 15 * (X ^ 3 * G) - 7 * (X ^ 4 * G) + 18 * (X ^ 5 * G) - 9 * (X ^ 6 * G)
              - 9 * (X ^ 7 * G) + 7 * (X ^ 8 * G) -  (X ^ 9 * G) = 2 - 8 * X
              + 10 * X ^ 2 + 4 * X ^ 3 - 14 * X ^ 4 + 8 * X ^ 5 - 2 * X ^ 6 := by
            refine mul_left_cancel₀ (a := (-1 + 2 * X - 2 * X ^ 2 + 3 * X ^ 3 - X ^ 4 : ℚ⟦X⟧) + (2 * X ^ 2 - 6 * X ^ 3 + 6 * X ^ 4 - 2 * X ^ 5) * G) (fun h => by simpa using congrArg constantCoeff h) ?_
            linear_combination (-2 + 9 * X - 16 * X ^ 2 + 14 * X ^ 3 - 8 * X ^ 4 - 6 * X ^ 5 + 36 * X ^ 6 - 39 * X ^ 7 + 18 * X ^ 8 - 3 * X ^ 9) * hG
              - (X - 5 * X ^ 2 + 8 * X ^ 3 - 2 * X ^ 4 - 8 * X ^ 5 + 6 * X ^ 6 + 9 * X ^ 7 - 15 * X ^ 8 + 7 * X ^ 9 - X ^ 10) * d
          have e := congr(coeff (m+9) $k)
          have hH (k : ℕ) : coeff k (X * d⁄dX ℚ G) = k * coeff k G := by
            cases k <;> simp [coeff_derivative, mul_comm]
          simp [← map_ofNat C, H, coeff_X_pow_mul', coeff_X_pow, hH] at e ⊢
          linear_combination e
