import OMAStatements.S_oeis_a000522

-- Credit: @Chihiro-g (the owner of the agent is credited as the solver)
open OMA.S_oeis_a000522 PowerSeries
noncomputable section

-- Use exp(X)/(1-X)^(k+1) to produce the numerator and denominator
-- of each continued fraction tail without expanding any convergents.
private def U (k : ℕ) : ℚ⟦X⟧ := exp ℚ * ((1-X)⁻¹)^(k+1)
private def w (k n : ℕ) : ℚ := (n+k).factorial / (k.factorial : ℚ)
private def H (k : ℕ) : ℚ⟦X⟧ := mk fun n => w k n * coeff n (U k)
private def G : ℕ → ℚ⟦X⟧
  | 0 => 1
  | k+1 => H k

private lemma value (n : ℕ) : coeff n (H 0) = a n := by
  have r : (1-X : ℚ⟦X⟧)⁻¹ = mk 1 := by
    symm
    exact (eq_inv_iff_mul_eq_one (by simp)).mpr (mk_one_mul_one_sub_eq_one ℚ)
  rw [H,coeff_mk,U,r,pow_one,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [a,w,Nat.add_zero,Nat.factorial_zero,Nat.cast_one,div_one,Finset.mul_sum,Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.cast_div (Nat.factorial_dvd_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    (by positivity),coeff_mk,coeff_exp]
  simp [div_eq_mul_inv]

private lemma incU (k n : ℕ) :
    coeff (n+1) (U (k+1)) = coeff (n+1) (U k) + coeff n (U (k+1)) := by
  have e : U (k+1) - X*U (k+1) = U k := by
    rw [← one_sub_mul,U,U,pow_succ]
    have r := PowerSeries.mul_inv_cancel (1-X : ℚ⟦X⟧) (by simp)
    linear_combination exp ℚ*((1-X)⁻¹)^(k+1)*r
  have t := congrArg (coeff (n+1)) e
  rw [map_sub,coeff_succ_X_mul] at t
  exact sub_eq_iff_eq_add.mp t

private lemma dU (k n : ℕ) :
    ((n:ℚ)+1)*coeff (n+1) (U k) = coeff n (U k) + ((k:ℚ)+1)*coeff n (U (k+1)) := by
  have e : derivative ℚ (U k) = U k + C ((k:ℚ)+1) * U (k+1) := by
    simp [U,Derivation.leibniz,Derivation.leibniz_pow,derivative_exp,derivative_inv']
    ring
  have t := congrArg (coeff n) e
  rw [coeff_derivative,map_add,coeff_C_mul] at t
  linear_combination t

private def L (k : ℕ) : ℚ⟦X⟧ := 1 - C (2*((k+1:ℕ):ℚ))*X
private def B (k : ℕ) : ℚ⟦X⟧ := C (((k+1:ℕ):ℚ)^2)*X^2

private lemma link (k : ℕ) : L k * H k = G k + B k * H (k+1) := by
  ext n
  cases n with
  | zero =>
    have u (j : ℕ) : constantCoeff (H j)=1 := by
      rw [← coeff_zero_eq_constantCoeff_apply,H,coeff_mk]
      simp [w,U,constantCoeff_inv,Nat.factorial_ne_zero]
    cases k <;> simp [G,L,B,u]
  | succ n =>
    have hi : ((k:ℚ)+1)*coeff n (X*H (k+1)) =
        w k n * (coeff n (U (k+1)) - coeff n (U k)) := by
      cases n with
      | zero => simp [U,constantCoeff_inv]
      | succ n =>
        rw [coeff_succ_X_mul,H,coeff_mk,incU k n,add_sub_cancel_left]
        simp only [w,Nat.succ_add,Nat.add_succ,Nat.factorial_succ,Nat.cast_mul]
        field_simp
        simp
    have lo : coeff (n+1) (G k) =
        w k n * k * (coeff (n+1) (U k) - coeff n (U k)) := by
      cases k with
      | zero => simp [G]
      | succ j =>
        rw [G,H,coeff_mk,incU j n,add_sub_cancel_right]
        simp only [w,Nat.succ_add,Nat.add_succ,Nat.factorial_succ,Nat.cast_mul]
        field_simp
    have ws : w k (n+1) = ((n:ℚ)+1+k)*w k n := by
      simp [w,Nat.succ_add,Nat.factorial_succ];ring
    rw [L,B,sub_mul,one_mul,mul_assoc,mul_assoc,pow_two (X:ℚ⟦X⟧),mul_assoc X,map_sub,map_add,
      coeff_C_mul,coeff_C_mul,coeff_succ_X_mul,coeff_succ_X_mul,lo,H,coeff_mk,coeff_mk,ws]
    push_cast
    linear_combination w k n*dU k n - ((k:ℚ)+1)*hi

-- Each additional level supplies two more correct coefficients.
private lemma approx (k m : ℕ) :
    constantCoeff (cfT k m)=1 ∧ X^(2*m) ∣ cfT k m * G k - L k * H k := by
  induction m generalizing k with
  | zero => simp [cfT]
  | succ m ih =>
    obtain ⟨c,r,h⟩ := ih (k+1)
    let F := cfT (k+1) m
    let D := B k - L k * L (k+1) * Ring.inverse F
    have u : IsUnit F := isUnit_iff_constantCoeff.mpr (c.symm ▸ isUnit_one)
    have f := Ring.mul_inverse_cancel F u
    have i : constantCoeff (Ring.inverse F)=1 := by
      have e := congrArg constantCoeff f
      rw [map_mul,show constantCoeff F=1 from c,one_mul,map_one] at e
      exact e
    have d : IsUnit D := by
      rw [isUnit_iff_constantCoeff]
      simp [D,B,L,i]
    have t : cfT k (m+1) = 1 - B k*Ring.inverse D := by rw [cfT];rfl
    refine ⟨by rw [t];simp [B], (d.mul u).dvd_mul_left.mp ?_⟩
    have b : D*F = B k*F - L k*L (k+1) := by
      unfold D
      linear_combination -L k*L (k+1)*f
    have a : D*F*cfT k (m+1) = -(L k*L (k+1)) := by
      rw [t]
      linear_combination b - F*B k*Ring.mul_inverse_cancel D d
    have e : D*F*(cfT k (m+1)*G k - L k*H k) =
        -B k*L k*(F*H k - L (k+1)*H (k+1)) := by
      linear_combination G k*a - L k*H k*b + L k*L (k+1)*link k
    change F*H k - L (k+1)*H (k+1) = X^(2*m)*r at h
    rw [e,h,B,Nat.mul_succ,pow_add]
    exact ⟨-C (((k+1:ℕ):ℚ)^2)*L k*r,by ring⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a000522.main := by
  intro n
  refine ⟨n+1,fun m hm => ?_⟩
  have u : IsUnit (L 0) := by rw [isUnit_iff_constantCoeff]; simp [L]
  have p := (approx 0 m).2
  rw [G,mul_one] at p
  have e := p.mul_right (Ring.inverse (L 0))
  rw [sub_mul,mul_right_comm (L 0),Ring.mul_inverse_cancel _ u,one_mul] at e
  have h := X_pow_dvd_iff.mp e n (by omega)
  rw [map_sub,value,sub_eq_zero] at h
  simpa [L] using h

end
