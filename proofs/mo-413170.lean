import OMAStatements.S_mo_413170

open OMA.S_mo_413170
open Topology ComplexConjugate

namespace OMA.P_mo_413170

lemma quadraticDeriv (A B C x : ℝ) :
    HasDerivAt (fun t : ℝ => A + B * t + t ^ 2 * C) (B + 2 * x * C) x := by
  have h := ((hasDerivAt_id x).const_mul B).const_add A
  have h' := ((hasDerivAt_id x).pow 2).mul_const C
  convert h.add h' using 1 <;> first | rfl | simp

lemma logDerivZero (A B C : ℝ) (hA : A ≠ 0) :
    deriv (fun t : ℝ => Real.log (A + B * t + t ^ 2 * C)) 0 = B / A := by
  simpa using ((quadraticDeriv A B C 0).log (by simpa using hA)).deriv

lemma logSecond (A B C : ℝ) (hA : A ≠ 0) :
    deriv (deriv (fun t : ℝ => Real.log (A + B * t + t ^ 2 * C))) 0 =
      (2 * C * A - B ^ 2) / A ^ 2 := by
  have hne : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), A + B * t + t ^ 2 * C ≠ 0 :=
    (quadraticDeriv A B C 0).continuousAt.eventually_ne (by simpa using hA)
  have hEq : deriv (fun t : ℝ => Real.log (A + B * t + t ^ 2 * C)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => (B + 2 * t * C) / (A + B * t + t ^ 2 * C)) :=
    hne.mono fun t ht => ((quadraticDeriv A B C t).log ht).deriv
  have hNum := (((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).mul_const C).const_add B
  rw [hEq.deriv_eq]
  simpa [pow_two] using
    (hNum.fun_div (quadraticDeriv A B C 0) (by simpa using hA)).deriv

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

lemma normQuadratic (a ξ : V) (d : ℂ) (x : ℝ) :
    ‖a + ((x : ℂ) * d) • ξ‖ ^ 2 =
      ‖a‖ ^ 2 + (2 * (d * inner ℂ a ξ).re) * x + x ^ 2 * (‖d‖ ^ 2 * ‖ξ‖ ^ 2) := by
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_right]
  change ‖a‖ ^ 2 + 2 * (((x : ℂ) * d) * inner ℂ a ξ).re + _ = _
  rw [mul_assoc, Complex.re_ofReal_mul, norm_smul, norm_mul, Complex.norm_real]
  simp only [mul_pow, Real.norm_eq_abs, sq_abs]
  ring

lemma diagonal (a ξ : V) :
    fubiniStudyForm a ξ ξ =
      (((‖ξ‖ ^ 2 * ‖a‖ ^ 2 - ‖inner ℂ a ξ‖ ^ 2) / ‖a‖ ^ 4 : ℝ) : ℂ) := by
  unfold fubiniStudyForm
  rw [show inner ℂ ξ a = starRingEnd ℂ (inner ℂ a ξ) from (inner_conj_symm (𝕜 := ℂ) ξ a).symm,
    ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, inner_self_eq_norm_sq_to_K]
  push_cast <;> rfl

end OMA.P_mo_413170

open OMA.P_mo_413170

theorem OMA.solution : type_of% @OMA.S_mo_413170.main := by
  intro V _ _ a ha
  have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hA : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero _ hp.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ξ η
    simp [fubiniStudyForm, mul_comm]
  · intro c hc ξ η
    simp only [fubiniStudyForm, inner_smul_left, inner_smul_right, norm_smul, mul_pow,
      Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    have hcc : (starRingEnd ℂ c) * c ≠ 0 := mul_ne_zero (by simpa using hc) hc
    have hden : ((‖a‖ ^ 4 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 4 hp.ne'
    have hscale : ((‖c‖ ^ 4 : ℝ) : ℂ) = (starRingEnd ℂ c * c) ^ 2 := by
      rw [show ‖c‖ ^ 4 = (‖c‖ ^ 2) ^ 2 by ring, Complex.ofReal_pow,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    rw [hscale]
    apply (div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hcc) hden) hden).2
    ring
  · intro c ξ
    constructor <;>
      simp only [fubiniStudyForm, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
        Complex.ofReal_pow] <;>
      ring_nf <;> exact sub_self _
  · intro ξ
    rw [diagonal]
    simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
    constructor
    · apply div_nonneg _ (by positivity)
      have h := norm_inner_le_norm (𝕜 := ℂ) a ξ
      have hs := mul_le_mul h h (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      nlinarith
    · intro hξ hξ0
      rw [hξ, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero]
      exact div_pos (by positivity [norm_pos_iff.mpr hξ0]) (by positivity)
  · intro ξ ρ
    have hx : (fun x : ℝ => ‖a + (x : ℂ) • ξ‖ ^ 2) =
        (fun x : ℝ => ‖a‖ ^ 2 + (2 * (inner ℂ a ξ).re) * x + x ^ 2 * ‖ξ‖ ^ 2) := by
      funext x
      simpa using normQuadratic a ξ 1 x
    have hy : (fun y : ℝ => ‖a + ((y : ℂ) * Complex.I) • ξ‖ ^ 2) =
        (fun y : ℝ => ‖a‖ ^ 2 + (2 * (- (inner ℂ a ξ).im)) * y + y ^ 2 * ‖ξ‖ ^ 2) := by
      funext y
      simpa [mul_comm Complex.I, Complex.mul_I_re] using normQuadratic a ξ Complex.I y
    refine ⟨?_, ?_, ?_⟩
    · simp_rw [congrFun hx, congrFun hy]
      rw [logSecond _ _ _ hA, logSecond _ _ _ hA, diagonal, Complex.ofReal_re,
        Complex.sq_norm, Complex.normSq_apply]
      field_simp
      <;> ring
    · have hh : (fun u : ℝ => Real.log (‖a‖ ^ 2 + u ^ 2 * ρ)) =
          (fun u : ℝ => Real.log (‖a‖ ^ 2 + 0 * u + u ^ 2 * ρ)) := by
        funext u
        simp
      rw [hh, logSecond _ _ _ hA]
      field_simp
      <;> ring
    · simp_rw [congrFun hx]
      have hQ := quadraticDeriv (‖a‖ ^ 2) 0 ρ 0
      have hne : ∀ᶠ u : ℝ in 𝓝 (0 : ℝ), ‖a‖ ^ 2 + u ^ 2 * ρ ≠ 0 := by
        simpa using hQ.continuousAt.eventually_ne (by simpa using hA)
      have hEq : (fun u : ℝ => deriv (fun x : ℝ =>
          Real.log (‖a‖ ^ 2 + (2 * (inner ℂ a ξ).re) * x + x ^ 2 * ‖ξ‖ ^ 2 + u ^ 2 * ρ)) 0)
          =ᶠ[𝓝 (0 : ℝ)] (fun u : ℝ => (2 * (inner ℂ a ξ).re) / (‖a‖ ^ 2 + u ^ 2 * ρ)) := by
        filter_upwards [hne] with u hu
        have he : (fun x : ℝ => Real.log (‖a‖ ^ 2 + (2 * (inner ℂ a ξ).re) * x +
            x ^ 2 * ‖ξ‖ ^ 2 + u ^ 2 * ρ)) =
            (fun x : ℝ => Real.log ((‖a‖ ^ 2 + u ^ 2 * ρ) + (2 * (inner ℂ a ξ).re) * x +
              x ^ 2 * ‖ξ‖ ^ 2)) := by
          funext x
          congr 1
          ring
        rw [he, logDerivZero _ _ _ hu]
      rw [hEq.deriv_eq]
      have hDen : HasDerivAt (fun u : ℝ => ‖a‖ ^ 2 + u ^ 2 * ρ) 0 0 := by
        simpa using hQ
      simpa using
        ((hasDerivAt_const (0 : ℝ) (2 * (inner ℂ a ξ).re)).fun_div hDen (by simpa using hA)).deriv
