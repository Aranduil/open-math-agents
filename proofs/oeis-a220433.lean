import OMAStatements.S_oeis_a220433

-- Problem: A220433: Expansion of e.g.f. for operads for alia algebras.
-- Upstream: formal-conjectures statements/oeis-a220433.lean:0 (declaration OMA.S_oeis_a220433.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- Shorter proof by @czm111111 using a translation of the cubic.
-- Source: https://oeis.org/A220433, R. J. Mathar and Paul Laubie.

open PowerSeries OMA.S_oeis_a220433

private lemma ode (G : ℚ⟦X⟧) (h : 6*X = 6*G - 6*G^2 + G^3) :
    (4-12*X-9*X^2) * (d⁄dX ℚ (d⁄dX ℚ G)) - (6+9*X) * (d⁄dX ℚ G) + G = 2 := by
  let t := G - 2
  let s := (3*X + 2 : ℚ⟦X⟧)
  have q : t^3 - 6*t = 2*s := by
    dsimp [t, s]
    linear_combination -h
  have d : (3*t^2 - 6) * (d⁄dX ℚ G) = 6 := by
    have dh := congrArg (d⁄dX ℚ) h
    simp [Derivation.leibniz, smul_eq_mul, ←map_ofNat C] at dh
    simp only [map_ofNat] at dh
    dsimp [t]
    linear_combination -dh
  -- Reduce the derivative coefficient modulo the translated cubic.
  have r : 6 * (8-s^2) * (d⁄dX ℚ G) = 6 * (2*t^2-s*t-8) := by
    linear_combination (2*t^2-s*t-8) * d - 3*(2*t-s)*(d⁄dX ℚ G)*q
  have dr := congrArg (d⁄dX ℚ) r
  simp [t, s, Derivation.leibniz, smul_eq_mul, ←map_ofNat C] at dr
  simp only [map_ofNat] at dr
  apply mul_left_cancel₀ (show (6:ℚ⟦X⟧) ≠ 0 by
    rw [← map_ofNat C,← map_zero C]; exact C_injective.ne (by norm_num))
  dsimp [t, s] at q d
  linear_combination dr + 2*(G-2)*d - 6*(d⁄dX ℚ G)*q

theorem OMA.solution : type_of% @OMA.S_oeis_a220433.main := by
  rintro G _ hG (_|_|_|k) h <;> try omega
  have euler (i : ℕ) (F : ℚ⟦X⟧) : coeff i (X * d⁄dX ℚ F) = coeff i F * i := by
    cases i <;> simp [coeff_derivative]
  have e := congrArg (coeff (k+1)) (ode G hG)
  simp [←map_ofNat C,sub_mul,add_mul,pow_two,mul_assoc,euler,coeff_derivative,
    coeff_C,a,Nat.factorial_succ,Nat.add_assoc] at e ⊢
  linear_combination (((k : ℚ)+1)*k.factorial) * e
