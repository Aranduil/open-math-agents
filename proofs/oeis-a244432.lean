import OMAStatements.S_oeis_a244432


open PowerSeries OMA.S_oeis_a244432 in
theorem OMA.solution : type_of% @OMA.S_oeis_a244432.main := by
  have z : constantCoeff L = 0 := by simp [L]
  let F := subst L (PowerSeries.exp ℚ)
  have c : coeff 0 F = 1 := by
    rw [show F = subst L (PowerSeries.exp ℚ) from rfl,coeff_subst' (.of_constantCoeff_zero' z),finsum_eq_single _ 0]
    · simp
    intro n hn
    simp [z,hn]
  have d : (1-2*X-X^2)*d⁄dX ℚ F = F := by
    have t (j) : coeff j (d⁄dX ℚ L) = (pell (j+1):ℚ) := by
      simp [coeff_derivative,L,show (j:ℚ)+1 ≠ 0 by positivity]
    have e : (1-2*X-X^2)*d⁄dX ℚ L = 1 := by
      ext (_|_|i) <;>
        simp [sub_mul,mul_assoc,sq,← map_ofNat C,t,coeff_zero_X_mul,
          -coeff_zero_eq_constantCoeff,pell]
    dsimp only [F]
    rw [derivative_subst (.of_constantCoeff_zero' z),derivative_exp]
    linear_combination F*e
  have r (n : ℕ) : a (n+2) = (2*(n+1:ℚ)+1)*a (n+1)+(n+1:ℚ)*n*a n := by
    have h := congrArg (coeff (n+1)) d
    simp only [a,← show F = subst L (PowerSeries.exp ℚ) from rfl,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    rcases n with _|n <;>
      simp [sub_mul,mul_assoc,sq,← map_ofNat C,coeff_derivative,coeff_zero_X_mul,
        -coeff_zero_eq_constantCoeff] at h ⊢
    · linear_combination h
    · linear_combination (((n+1).factorial:ℚ)*(n+2))*h
  suffices ∀ k i : ℕ, ∃ z : ℤ, a (7*k+i) = 7^k*z by
    intro k _ n hn
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact this k i
  intro k
  induction k with
  | zero =>
    intro i
    simp only [mul_zero,zero_add,pow_zero,one_mul]
    induction i using Nat.twoStepInduction with
    | zero => exact ⟨1,by simpa [a,F] using c⟩
    | one =>
      have t := congrArg (coeff 0) d
      simp [sub_mul,mul_assoc,sq,← map_ofNat C,coeff_derivative,coeff_zero_X_mul,
        -coeff_zero_eq_constantCoeff,c] at t
      exact ⟨1,by simpa [a,F] using t⟩
    | more i x y =>
      obtain ⟨u,hu⟩ := x
      obtain ⟨v,hv⟩ := y
      exact ⟨(2*(i+1)+1)*v+(i+1)*i*u,by rw [r,hu,hv];push_cast;ring⟩
  | succ k ih =>
    choose b hb using ih
    have t (i : ℕ) : 7 ∣ b (i+2) - ((2*(i+1)+1)*b (i+1)+(i+1)*i*b i) := by
      have f := r (7*k+i)
      rw [Nat.add_assoc,Nat.add_assoc,hb,hb,hb] at f
      refine ⟨2*k*b (i+1) + k*(7*k+2*i+1)*b i,?_⟩
      apply Int.cast_injective (α:=ℚ)
      apply mul_left_cancel₀ (show (7:ℚ)^k ≠ 0 by positivity)
      push_cast at f ⊢
      linear_combination f
    have h (i : ℕ) : 7 ∣ b (7+i) := by
      have f := t 0; have g := t 1; have j := t 2
      have l := t 3; have m := t 4; have o := t 5; have w := t 6
      norm_num at f g j l m o w
      induction i using Nat.twoStepInduction with
      | zero => norm_num; omega
      | one => norm_num; omega
      | more i x y =>
        have e := t (7+i)
        rw [← Nat.add_assoc]
        exact (dvd_sub_left (dvd_add (dvd_mul_of_dvd_right y _) (dvd_mul_of_dvd_right x _))).mp e
    intro i
    obtain ⟨u,h⟩ := h i
    refine ⟨u,?_⟩
    rw [show 7*(k+1)+i = 7*k+(7+i) by ring,hb,h,pow_succ]
    push_cast
    ring
