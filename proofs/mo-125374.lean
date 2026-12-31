import OMAStatements.S_mo_125374

namespace OMA.S_mo_125374.Helper

theorem integ (a b : ℝ) :
    (∫ x in (0:ℝ)..1, ((2*a-b) + 3*(b-a)*x)^2) = a^2 - a*b + b^2 := by
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
      (fun x : ℝ => (2*a-b)^2*x + (2*a-b)*(3*(b-a))*x^2 + (3*(b-a))^2*x^3/3)
      (((2*a-b) + 3*(b-a)*x)^2) x := by
    intro x _
    have := ((((hasDerivAt_id x).const_mul ((2*a-b)^2)).add
      (((hasDerivAt_id x).pow 2).const_mul ((2*a-b)*(3*(b-a))))).add
      ((((hasDerivAt_id x).pow 3).const_mul ((3*(b-a))^2)).div_const 3))
    exact this.congr_deriv (by simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · ring
  · exact (by fun_prop : Continuous fun x : ℝ => ((2*a-b) + 3*(b-a)*x)^2).intervalIntegrable _ _

end OMA.S_mo_125374.Helper

open OMA.S_mo_125374 in
theorem OMA.solution : type_of% @OMA.S_mo_125374.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s l r
    simp only [hermite, hermiteSlope]
    exact ⟨by ring,by ring,by ring,by ring⟩
  · intro s l r u
    constructor
    · have := (((hasDerivAt_id u).const_mul l).add
        (((hasDerivAt_id u).pow 2).const_mul (3*s-2*l-r))).add
        (((hasDerivAt_id u).pow 3).const_mul (l+r-2*s))
      exact this.congr_deriv (by simp [hermiteSlope]; ring)
    · have h := (hasDerivAt_id u).const_mul (2*(3*s-2*l-r))
      refine (((h.const_add l).add (((hasDerivAt_id u).pow 2).const_mul
        (3*(l+r-2*s)))).congr_deriv ?_)
      simp [accel]; ring
  · intro n s d h0 hn
    have key : ∀ i, (∫ x in (0:ℝ)..1, (accel (s i) (s i-d i/2) (s i+d (i+1)/2) x)^2)
        = d i ^2 - d i * d (i+1) + d (i+1)^2 := by
      intro i
      rw [← Helper.integ (d i) (d (i+1))]
      congr 1
      funext x
      simp only [accel]; ring
    simp only [key]
    have tel := Finset.sum_range_sub (fun i => d i ^2) n
    simp only [h0,hn,Finset.sum_sub_distrib] at tel
    simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      show ∀ i, 2*d (i+1)*d i=2*(d i*d (i+1)) by intros;ring,← Finset.mul_sum]
    linarith
  · intro a b c
    simp only [localEnergy]
    constructor
    · intro h
      by_contra hne
      set k := a - 2*b + c
      have h1 := h (-k/12)
      have : 0 < k^2 := by positivity
      nlinarith
    · intro h t
      nlinarith [congrArg (fun z => 2*t*z) h,sq_nonneg t]
