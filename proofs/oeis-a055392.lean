import OMAStatements.S_oeis_a055392

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a055392.lean (via LTS Wiki)

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a055392.main := by
  intro T W G h1 _ h2 _ h3 _ n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  have t1 := congrArg (d⁄dX ℚ) h3
  simp [← map_ofNat C] at t1
  simp only [map_ofNat] at t1
  have t2 := congrArg (d⁄dX ℚ) h2
  have t3 := congrArg (d⁄dX ℚ) h1
  simp [← map_ofNat C] at t2 t3
  simp only [map_ofNat] at t2 t3
  have e3 : (2 - 8 * X) * d⁄dX ℚ T = -4 * T := by
    linear_combination T * t3 - 2 * d⁄dX ℚ T * h1
  have e4 : (10 - 8 * X - 128 * X ^ 2) * d⁄dX ℚ W = (8 - 32 * X) * W + 12 * T * W := by
    linear_combination ((3 - 12 * X) * W + (2 - 8 * X) * T * W) * t2 - (3 * W + 2 * T * W) * e3
      + ((-6 + 24 * X) * d⁄dX ℚ W + (-4 + 16 * X) * T * d⁄dX ℚ W) * h2 + (8 * W + (8
      - 32 * X) * d⁄dX ℚ W) * h1
  have e5 : (20 - 16 * X - 256 * X ^ 2) * d⁄dX ℚ G = (8 - 32 * X) * W + 12 * T * W := by
    linear_combination (10 - 8 * X - 128 * X ^ 2) * t1 + e4
  have t4 := congrArg (d⁄dX ℚ) e5
  simp [← map_ofNat C] at t4
  simp only [map_ofNat] at t4
  -- Use the Euler operator G ↦ (X G)′ to keep coefficient extraction diagonal.
  have key :
      4000 * G - 6000 * d⁄dX ℚ (X * G) + 2000 * d⁄dX ℚ (X * d⁄dX ℚ (X * G)) + 4800 * (X * G)
        - 6800 * (X * d⁄dX ℚ (X * G)) + 2000 * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))
        + 32640 * (X * (X * G)) - 33040 * (X * (X * d⁄dX ℚ (X * G)))
        + 2000 * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))) - 1060136 * (X * (X * (X * G)))
        + 1623660 * (X * (X * (X * d⁄dX ℚ (X * G))))
        - 560644 * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))))
        + 222456 * (X * (X * (X * (X * G)))) - 200072 * (X * (X * (X * (X * d⁄dX ℚ (X * G)))))
        + 2000 * (X * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))))
        + 5882160 * (X * (X * (X * (X * (X * G)))))
        - 12548608 * (X * (X * (X * (X * (X * d⁄dX ℚ (X * G))))))
        + 6274304 * (X * (X * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))))) =
      800 * X ^ 2 + 1440 * X ^ 3 + 12192 * X ^ 4 - 196072 * X ^ 5 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    refine mul_left_cancel₀ (a := (-5 + 4 * X + 64 * X ^ 2 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    linear_combination (-500 * X ^ 2 - 500 * X ^ 3 - 500 * X ^ 4 + 140161 * X ^ 5 - 500 * X ^ 6
      - 1568576 * X ^ 7) * t4 + (-200 * X ^ 2 - 6760 * X ^ 3 - 14568 * X ^ 4 - 48518 * X ^ 5
      + 1568576 * X ^ 6) * e5 + (-400 * X ^ 2 + 880 * X ^ 3 - 3216 * X ^ 4 + 122420 * X ^ 5
      - 392144 * X ^ 6 + (-600 * X ^ 2 - 1080 * X ^ 3 - 9144 * X ^ 4
      + 147054 * X ^ 5) * T) * e4 + (-3000 * X ^ 2 - 15000 * X ^ 3 - 63000 * X ^ 4
      + 588966 * X ^ 5 + 2352864 * X ^ 6) * W * e3 + (-4000 * X ^ 2 - 4000 * X ^ 3
      - 4000 * X ^ 4 + 1121288 * X ^ 5 - 4000 * X ^ 6 - 12548608 * X ^ 7) * h3 + (-7200 * X ^ 2
      - 12960 * X ^ 3 - 109728 * X ^ 4 + 1764648 * X ^ 5) * W * h1
  have := congrArg (coeff (m + 6)) key
  simp [← map_ofNat C, coeff_derivative, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination (1 / 4 : ℚ) * this
