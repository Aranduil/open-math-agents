import OMAStatements.S_oeis_a157125


set_option maxHeartbeats 1000000 in
open PowerSeries OMA.S_oeis_a157125 in
theorem OMA.solution : type_of% @OMA.S_oeis_a157125.main := by
  have z : (2 : ℚ⟦X⟧) ≠ 0 := ne_of_apply_ne constantCoeff (by simp [← map_ofNat C])
  constructor
  · have root (f : ℚ⟦X⟧) (h : constantCoeff f = 1) :
        ∃ s : ℚ⟦X⟧, s^2 = f ∧ constantCoeff s = 1 := by
      have t : constantCoeff (f-1) = 0 := by simp [h]
      let E := substAlgHom (HasSubst.of_constantCoeff_zero' t) (R := ℚ)
      refine ⟨E (PowerSeries.binomialSeries ℚ (1/2:ℚ)),?_,?_⟩
      · rw [← map_pow,sq (PowerSeries.binomialSeries ℚ _),← binomialSeries_add,
          show (1/2+1/2:ℚ) = (1:ℕ) by norm_num,binomialSeries_nat,pow_one,map_add,map_one]
        dsimp [E]
        rw [substAlgHom_X]
        ring
      · have k : constantCoeff (E (PowerSeries.binomialSeries ℚ (1/2:ℚ)-1)) = 0 := by
          dsimp [E]
          rw [coe_substAlgHom]
          exact constantCoeff_subst_eq_zero t _ (by simp)
        simpa [sub_eq_zero] using k
    obtain ⟨u,hu,cu⟩ := root (1+X^2+4*X^3) (by simp)
    obtain ⟨v,hv,cv⟩ := root (1+X^2) (by simp)
    have e := PowerSeries.mul_inv_cancel (v*(u+v)) (by simp [cu,cv])
    refine ⟨u,v,2*(1-X)*(v*(u+v))⁻¹,hu,cu,hv,cv,?_⟩
    linear_combination (1-X)*(u-v)*e - (1-X)*v*(v*(u+v))⁻¹*(hu-hv)
  rintro u v A ⟨hu,cu,hv,cv,h⟩ n hn
  let S := u*v⁻¹
  have sv : S*v = u := by simp only [S,mul_assoc,PowerSeries.inv_mul_cancel v (by simp [cv]),mul_one]
  have s : (1+X^2)*S^2 = 1+X^2+4*X^3 := by rw [← hv,mul_comm,← mul_pow,sv,hu,hv]
  have a : 2*X^3*A = (1-X)*(S-1) := by
    apply mul_right_cancel₀ (ne_of_apply_ne constantCoeff (by simp [cv]) : v ≠ 0)
    linear_combination h - (1-X)*sv
  let D := (X : ℚ⟦X⟧) • d⁄dX ℚ
  have dx : D X = X := by simp [D]
  have dc (j : ℕ) [j.AtLeastTwo] : D (OfNat.ofNat j) = 0 := D.map_natCast j
  let P : ℚ⟦X⟧ := (1+X^2)*(1+X^2+4*X^3)
  have r : P*D S = 2*X^3*(3+X^2)*S := by
    have d := congrArg D s
    simp [Derivation.leibniz,Derivation.leibniz_pow,dc,dx] at d
    apply mul_left_cancel₀ z
    dsimp [P]
    linear_combination (1+X^2)*S*d - (2*X^2*S+2*(1+X^2)*D S)*s
  have dr := congrArg D r
  have b := congrArg D a
  have c := congrArg D b
  simp [P,Derivation.leibniz,Derivation.leibniz_pow,dc,dx] at dr b c
  have ode : (-6-4*X-4*X^2-2*X^3+24*X^5)*A +
      (1+6*X^2+10*X^3+5*X^4+22*X^5)*D A +
      (1+2*X^2+4*X^3+X^4+4*X^5)*D (D A) = -6-2*X^3 := by
    apply mul_left_cancel₀ (mul_ne_zero z (pow_ne_zero 3 X_ne_zero))
    dsimp [P] at r
    linear_combination (1+X^2)*(1+X^2+4*X^3)*c +
      (-2*X^5-X^4-14*X^3-6*X^2-5)*b + (-6*X^5-6*X^4+4*X^3-4*X^2-4*X)*a +
      (1-X)*dr + (3*X-5)*r
  have ct (F i) : coeff i (D F) = coeff i F * i := by
    cases i <;> simp [D,coeff_derivative]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have f := congrArg (coeff (m+5)) ode
  simp (disch := omega) [← map_ofNat C,add_mul,sub_mul,mul_assoc,coeff_X_pow_mul',
    coeff_X_pow,-coeff_zero_eq_constantCoeff,ct] at f ⊢
  linear_combination f
