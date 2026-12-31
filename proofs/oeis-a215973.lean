import OMAStatements.S_oeis_a215973

/-!
# OEIS A215973: Mathar-type recurrence for `a(n) = ∑_{k<n} a(k) (1 + a(n-1-k))`

`a(0) = 1`, `a(n+1) = ∑_{k ≤ n} a(k) (1 + a(n-k))`. With `H = 1/(1-x)` this says `∑ a(n+1) xⁿ = A (H + A)`.

Let `A = ∑ a(n) xⁿ`. The defining rule, read coefficient by coefficient, is the quadratic equation

  `U A² - V A + N = 0`,  `U = -x**2 + x`,  `V = 1 - 2*x`,  `N = 1 - x`.

Differentiating it and eliminating `A²` and `A³` with the equation itself gives a first order
linear differential equation `p A' + q A = r` with polynomial coefficients, and comparing the
coefficients of `xⁿ` beyond the degree of `r` gives the conjectured recurrence.
-/

open PowerSeries OMA.S_oeis_a215973

namespace OMA.A215973

/-- The generating function `A = ∑ a(n) xⁿ`. -/
noncomputable def A : ℤ⟦X⟧ := PowerSeries.mk a

noncomputable def H : ℤ⟦X⟧ := PowerSeries.mk fun _ => 1

lemma quad : (X-X*X)*(A*A)-(1-X-X)*A+(1-X) = 0 := by
  have u : (1-X)*H=1 := by
    rw [sub_mul,one_mul]
    ext (_|m) <;> simp [H]
  have v : X*(A*(H+A)) = A-1 := by
    ext (_|m)
    · simp [A,a]
    rw [coeff_succ_X_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i A * coeff j (H+A))]
    simp [A,H,a]
    exact (Fin.sum_univ_eq_sum_range (fun k => a k * (1+a (m-k))) (m+1)).symm
  linear_combination (1-X)*v - (X*A)*u

lemma ode :
    (1-9*X+20*X^2-16*X^3+4*X^4)*(X*derivative ℤ A) +
    (1-6*X+12*X^2-10*X^3+2*X^4)*A = 1-2*X+3*X^2-2*X^3 := by
  have h := congrArg (derivative ℤ) quad
  simp only [map_add,map_sub,map_zero,Derivation.leibniz,Derivation.map_one_eq_zero,
    derivative_X,smul_eq_mul] at h
  let U : ℤ⟦X⟧ := X-X*X
  let V : ℤ⟦X⟧ := 1-2*X
  linear_combination (norm := (dsimp [U,V]; ring))
    U*(2*U*A-V)*h + (-4*U^2*derivative ℤ A-2*U*V*A-V^2-4*U)*quad

end OMA.A215973

open OMA.A215973 in
theorem OMA.solution : type_of% @OMA.S_oeis_a215973.main := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m,n=m+4 := ⟨n-4,by omega⟩
  have e (k : ℕ) : coeff k (X*derivative ℤ A) = k*a k := by
    cases k <;> simp [A,coeff_derivative] <;> ring
  have h := congrArg (coeff (m+4)) ode
  simp only [add_mul,sub_mul,one_mul,mul_assoc,map_add,map_sub,←map_ofNat C,coeff_C_mul,
    coeff_X_pow_mul',coeff_X_pow,coeff_X,coeff_one,e,coeff_succ_X_mul] at h
  simp [e,A,coeff_derivative] at h
  simp only [Nat.reduceSubDiff]
  push_cast
  linear_combination h
