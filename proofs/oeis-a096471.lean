import OMAStatements.S_oeis_a096471

-- Problem: A096471: Number of degree-n permutations with exactly one even cycle.
-- Upstream: formal-conjectures statements/oeis-a096471.lean:0 (declaration OMA.S_oeis_a096471.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

open PowerSeries OMA.S_oeis_a096471

-- Extract both differential equations through the same first-order operator.
theorem OMA.solution : type_of% @OMA.S_oeis_a096471.main := by
  intro S L G hS h0 _ hL hG n hn
  have t : (2 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    simpa [map_ofNat] using congrArg constantCoeff h
  let D (F : ℚ⟦X⟧) := (1-X^2)*d⁄dX ℚ F - F
  have s : D S = 0 := by
    have nz : S ≠ 0 := by rintro rfl; simp at h0
    apply mul_left_cancel₀ (mul_ne_zero t nz)
    have e := congrArg (derivative ℚ) hS
    simp [Derivation.leibniz,sq] at e
    unfold D
    linear_combination (1+X)*e-hS
  have g : D G = X*S := by
    apply mul_left_cancel₀ t
    have e := congrArg (derivative ℚ) hG
    simp [Derivation.leibniz,show d⁄dX ℚ (2:ℚ⟦X⟧) = 0 from (derivative ℚ).map_natCast 2] at e
    unfold D at *
    linear_combination (1-X^2)*e-hG-L*s-S*hL
  have d (F : ℚ⟦X⟧) (k : ℕ) : coeff (k+1) (D F) =
      ((k:ℚ)+2)*coeff (k+2) F - k*coeff k F - coeff (k+1) F := by
    cases k <;> simp [D,sub_mul,sq,mul_assoc,coeff_derivative] <;> ring
  have b (k : ℕ) := d G k
  simp only [g,coeff_succ_X_mul] at b
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := d S (m+1)
  have f := d S m
  simp only [s,map_zero,b,a,Nat.reduceSubDiff,Nat.factorial_succ] at h f ⊢
  push_cast at h f ⊢
  linear_combination (m.factorial:ℚ)*(m+1)*(m+2)*(f-(m+4)*h)
