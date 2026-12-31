import OMAStatements.S_oeis_a066802

open PowerSeries OMA.S_oeis_a066802
noncomputable section
private abbrev P := PowerSeries ℚ

private lemma twoNe : (2:P) ≠ 0 := by
  intro h
  have t := congrArg constantCoeff h
  rw [map_ofNat,map_zero] at t
  norm_num at t

private lemma dn (i : ℕ) [i.AtLeastTwo] : derivative ℚ (ofNat(i))=0 := by
  rw [← map_ofNat C,derivative_C]

-- Keep the square root R as a second coordinate on the curve. Multiplication
-- by XR clears both denominators when the defining equations are differentiated.
private lemma curve (g : P)
    (h : (2*X*g-(1+X)*(1-6*X+X^2))^2 = (X^2-1)^2*(1-14*X+X^2)) :
    g ≠ 0 ∧ ∃ r : P, r ≠ 0 ∧ r^2 = 1-14*X+X^2 ∧
      2*X*g-(1+X)*(1-6*X+X^2)=(X^2-1)*r := by
  have u : IsUnit (X^2-1 : P) := isUnit_iff_constantCoeff.mpr (by simp)
  constructor
  · have e : X*g^2-(1+X)*(1-6*X+X^2)*g+(1+X)^4=0 := by
      apply mul_left_cancel₀ (show 4*(X:P) ≠ 0 by rw [show (4:P)=2*2 by ring];exact mul_ne_zero (mul_ne_zero twoNe twoNe) X_ne_zero)
      linear_combination h
    rintro rfl
    have t := congrArg constantCoeff e
    simp at t
  obtain ⟨r,hr⟩ := (u.dvd : X^2-1 ∣ 2*X*g-(1+X)*(1-6*X+X^2))
  rw [hr,mul_pow] at h
  have sq := mul_left_cancel₀ (pow_ne_zero 2 u.ne_zero) h
  refine ⟨r,?_,sq,hr⟩
  rintro rfl
  have t := congrArg constantCoeff sq
  simp at t

private def flow (g r : P) := -2+8*X-6*X^2+(1-3*X)*r+(1+2*X)*g

private lemma tangent (g r : P) (hs : r^2 = 1-14*X+X^2)
    (he : 2*X*g-(1+X)*(1-6*X+X^2)=(X^2-1)*r) :
    r*derivative ℚ r=X-7 ∧ X*r*derivative ℚ g=flow g r := by
  have dr := congrArg (derivative ℚ) hs
  have dg := congrArg (derivative ℚ) he
  simp [Derivation.leibniz,dn,smul_eq_mul] at dr dg
  have h : r*derivative ℚ r = X-7 := by
    apply mul_left_cancel₀ twoNe
    linear_combination dr
  refine ⟨h,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero twoNe (X_ne_zero (R:=ℚ)))
  unfold flow
  linear_combination X*r*dg + X*(X^2-1)*h - (r+2*X+1)*he + (X^2+1)*hs


-- A telescoping certificate for the diagonal. Its derivative accounts
-- for the factor n that appears when coefficient n is extracted.
private def cert (k g r : P) : P :=
  -2*g^2 + 9*k^2*(-g^2 + 4*g + r*X^3 - 7*r*X^2 - 13*r*X - 5*r + X^4 - 14*X^3 + 16*X^2 + 30*X - 1) + 3*k*(3*g^2 - 8*g - 3*r*X^3 + 19*r*X^2 + 27*r*X + 5*r - 3*X^4 + 40*X^3 - 46*X^2 - 80*X + 9) + 2*r*X^3 - 10*r*X^2 - 14*r*X - 2*r + 2*X^4 - 24*X^3 + 16*X^2 + 40*X - 2

set_option maxHeartbeats 5000000 in
private lemma identity (k g r : P) (hk : derivative ℚ k=0)
    (hs : r^2 = 1-14*X+X^2)
    (he : 2*X*g-(1+X)*(1-6*X+X^2)=(X^2-1)*r) :
    g*(X*r*derivative ℚ (cert k g r))+
      (2*(k-1)*(X*r*derivative ℚ g)-k*r*g)*cert k g r =
      r*g*(3*k*(3*k-1)*(3*k-2)*g^2-8*(6*k-1)*(6*k-3)*(6*k-5)*X) := by
  have hj : 2*r*g-9+5*X+13*X^2-X^3+(5+4*X-X^2)*r+2*g=0 := by
    apply mul_left_cancel₀ (X_ne_zero (R:=ℚ))
    linear_combination (r+1)*he + (X^2-1)*hs
  obtain ⟨dr,dg⟩ := tangent g r hs he
  unfold flow at dg
  simp [cert,Derivation.leibniz,dn,smul_eq_mul,hk]
  apply mul_left_cancel₀ twoNe
  linear_combination
    2*g*X*(9*k^2*(X^3 - 7*X^2 - 13*X - 5) + 3*k*(-3*X^3 + 19*X^2 + 27*X + 5) + 2*X^3 - 10*X^2 - 14*X - 2)*dr +
    (2*g*(2*(-2*g + 9*k^2*(2 - g) + 3*k*(3*g - 4)))+4*(k-1)*(-2*g^2 + 9*k^2*(-g^2 + 4*g + r*X^3 - 7*r*X^2 - 13*r*X - 5*r + X^4 - 14*X^3 + 16*X^2 + 30*X - 1) + 3*k*(3*g^2 - 8*g - 3*r*X^3 + 19*r*X^2 + 27*r*X + 5*r - 3*X^4 + 40*X^3 - 46*X^2 - 80*X + 9) + 2*r*X^3 - 10*r*X^2 - 14*r*X - 2*r + 2*X^4 - 24*X^3 + 16*X^2 + 40*X - 2))*dg +
    (12*g*X^3 - 40*g*X^2 - 28*g*X + 9*k^3*(-5*g*X^3 + 24*g*X^2 + 29*g*X + 6*X^4 - 2*X^3 + 156*X^2 + 98*X - 66) + 3*k^2*(33*g*X^3 - 152*g*X^2 - 141*g*X + 20*g - 36*X^4 - 776*X^2 - 480*X + 332) + 2*k*(-32*g*X^3 + 134*g*X^2 + 98*g*X - 8*g + 33*X^4 + 19*X^3 + 530*X^2 + 317*X - 227) - 12*X^4 - 20*X^3 - 136*X^2 - 76*X + 52)*hs +
    (9*k^3*(-4*g^2 - 3*g*r*X + 10*g*r - 3*g*X^2 + 35*g*X + 15*g + 18*r*X^2 - 90*r*X + 46*r + 18*X^3 - 192*X^2 - 220*X + 112) + 3*k^2*(12*g^2 + 9*g*r*X - 30*g*r + 9*g*X^2 - 105*g*X - 53*g - 108*r*X^2 + 504*r*X - 252*r - 108*X^3 + 1116*X^2 + 924*X - 524) + 2*k*(-4*g^2 - 3*g*r*X + 10*g*r - 3*g*X^2 + 35*g*X + 23*g + 99*r*X^2 - 405*r*X + 193*r + 99*X^3 - 966*X^2 - 436*X + 318) - 36*r*X^2 + 108*r*X - 44*r - 36*X^3 + 312*X^2 + 80*X - 72)*he +
    (-(3*k - 2)*(6*g^2*k^2 - 2*g^2*k - 3*g*k^2 + 5*g*k + 18*k^2 - 20*k + 2))*hj
private def left (k : ℚ) := 3*k*(3*k-1)*(3*k-2)
private def right (k : ℚ) := 8*(6*k-1)*(6*k-3)*(6*k-5)

private lemma recurrence (g r : P) (hg : g ≠ 0) (hr : r ≠ 0)
    (hs : r^2 = 1-14*X+X^2)
    (he : 2*X*g-(1+X)*(1-6*X+X^2)=(X^2-1)*r) (n : ℕ) :
    left (n+1) * coeff (n+1) (g^(2*(n+1))) = right (n+1) * coeff n (g^(2*n)) := by
  let k : P := C ((n:ℚ)+1)
  let F := g^(2*n)
  let J := cert k g r
  have d : g*derivative ℚ F = 2*(k-1)*F*derivative ℚ g := by
    have u (m : ℕ) : g*derivative ℚ (g^m) = m*g^m*derivative ℚ g := by
      cases m with
      | zero => simp
      | succ m =>
        rw [Derivation.leibniz_pow,smul_eq_mul,Nat.add_sub_cancel,pow_succ,Nat.cast_succ]
        ring
    unfold F
    rw [u]
    simp [k]
  have step : X*derivative ℚ (J*F)-k*(J*F) =
      C (left (n+1))*(g^(2*(n+1)))-X*(C (right (n+1))*F) := by
    apply mul_left_cancel₀ (mul_ne_zero hr hg)
    have t := identity k g r derivative_C hs he
    rw [Nat.mul_add,Nat.mul_one,pow_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    simp only [left,right,map_mul,map_sub,map_ofNat,map_one]
    change r*g*(X*(J*derivative ℚ F+F*derivative ℚ J)-k*(J*F)) =
      r*g*(3*k*(3*k-1)*(3*k-2)*(F*g^2)-X*(8*(6*k-1)*(6*k-3)*(6*k-5)*F))
    linear_combination F*t + X*r*J*d
  have e := congrArg (coeff (n+1)) step
  simp only [k,map_sub,coeff_succ_X_mul,coeff_derivative,coeff_C_mul] at e
  unfold F at e
  linear_combination -e

private lemma ratio (n : ℕ) :
    left (n+1) * (a (n+1):ℚ) = right (n+1) * (a n:ℚ) := by
  have h (j : ℕ) : (a j:ℚ) =
      ((6*j).factorial : ℚ) / ((3*j).factorial * (3*j).factorial : ℚ) := by
    rw [eq_div_iff (by positivity),← mul_assoc]
    have t := Nat.choose_mul_factorial_mul_factorial (show 3*j ≤ 6*j by omega)
    rw [show 6*j-3*j=3*j by omega] at t
    unfold a
    exact_mod_cast t
  rw [h,h,show 6*(n+1)=6*n+6 by omega,show 3*(n+1)=3*n+3 by omega]
  simp only [left,right,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a066802.main := by
  intro g h n
  obtain ⟨hg,r,hr,hs,he⟩ := curve g h
  induction n with
  | zero => simp [a]
  | succ n ih =>
    have t := recurrence g r hg hr hs he n
    rw [ih,← ratio] at t
    have p : 0 < left ((n:ℚ)+1) := by
      unfold left
      ring_nf
      positivity
    exact mul_left_cancel₀ p.ne' t
end
