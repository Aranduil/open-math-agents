import OMAReductions.R_mo_515349_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
namespace PrimeZeroExpansion

open OMA.S_mo_515349 Real Finset
open scoped ComplexConjugate

theorem finite_zeros (T : ℝ) : (criticalZeros T).Finite := by
  apply (isCompact_closedBall (0 : ℂ) (1+T)).inter_riemannZetaZeros_finite.subset
  rintro z ⟨hr,hi,ht,hz⟩
  refine ⟨?_, mem_riemannZetaZeros.mpr hz⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [hr, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hi]
  linarith

theorem triangle (A : Finset ℕ) (f : ℕ → ℕ → ℝ) (hs : ∀ q p, f q p = f p q) :
    ∑ q ∈ A, ∑ p ∈ A, f q p =
      (∑ q ∈ A, f q q) + 2 * ∑ q ∈ A, ∑ p ∈ A with q < p, f q p := by
  have he : ∀ q p, f q p = (if q = p then f q q else 0) +
      ((if q < p then f q p else 0) + (if p < q then f p q else 0)) := by
    intro q p
    rcases lt_trichotomy q p with h|h|h
    · simp [h.ne,h,not_lt.mpr h.le]
    · subst p; simp
    · simp [h.ne',h,not_lt.mpr h.le,hs q p]
  calc
    _ = ∑ q ∈ A, ∑ p ∈ A, ((if q = p then f q q else 0) +
          ((if q < p then f q p else 0) + (if p < q then f p q else 0))) :=
      sum_congr rfl fun q _ => sum_congr rfl fun p _ => he q p
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq, sum_filter, two_mul]
      congr 1
      · exact sum_congr rfl fun q hq => if_pos hq
      · congr 1
        rw [sum_comm]

theorem scale (p : ℕ) (hp : p.Prime) (z : ℂ) (hz : z.re = 1/2) :
    (p : ℂ)^z * conj ((p : ℂ)^z) = (p : ℂ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hp',hz,← Real.sqrt_eq_rpow, Real.sq_sqrt hp'.le]

noncomputable def term (z : ℂ) (p : ℕ) : ℂ := (log p : ℂ) / (p : ℂ)^z

theorem pair (z : ℂ) (hz : z.re = 1/2) (p q : ℕ) (hp : p.Prime) :
    (term z q * conj (term z p)).re =
      log q * (log p * (((p : ℂ)^z / (q : ℂ)^z).re / (p : ℝ))) := by
  have hb : (p : ℂ)^z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hp.ne_zero))
  have e : conj (term z p) = (log p : ℂ) * ((p : ℂ)^z / p) := by
    unfold term
    rw [map_div₀, Complex.conj_ofReal]
    conv_rhs =>
      arg 2
      arg 2
      rw [← scale p hp z hz]
    rw [←mul_div_assoc, mul_comm _ ((p : ℂ)^z), mul_div_mul_left _ _ hb]
  rw [e]
  have a : term z q * ((log p : ℂ) * ((p : ℂ)^z / p)) =
      (log q : ℂ) * ((log p : ℂ) * (((p : ℂ)^z / (q : ℂ)^z) / (↑(p : ℝ) : ℂ))) := by
    unfold term
    rw [Complex.ofReal_natCast]
    ring
  rw [a]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofReal_re,
    zero_mul, sub_zero]

theorem expand (z : ℂ) (hz : z.re = 1/2) (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) :
    ‖primePolynomial A z‖ ^ 2 =
      diagonal A + 2 * ∑ q ∈ A, ∑ p ∈ A with q < p,
        log q * (log p * (((p : ℂ)^z / (q : ℂ)^z).re / (p : ℝ))) := by
  let f := fun q p => (term z q * conj (term z p)).re
  have hs : ∀ q p, f q p = f p q := by
    intro q p
    simp [f,Complex.mul_re]
    ring
  have hex : ‖primePolynomial A z‖ ^ 2 = ∑ q ∈ A, ∑ p ∈ A, f q p := by
    rw [primePolynomial,norm_neg,← Complex.normSq_eq_norm_sq,← Complex.ofReal_re
      (Complex.normSq _),← Complex.mul_conj,map_sum,Finset.sum_mul,Complex.re_sum]
    simp only [Finset.mul_sum, Complex.re_sum, term, f]
  rw [hex,triangle A f hs]
  congr 1
  · apply sum_congr rfl
    intro q hq
    have hq' := hA q hq
    have hn : (q : ℂ)^z ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hq'.ne_zero))
    dsimp [f]
    rw [pair z hz q q hq', div_self hn, Complex.one_re]
    ring
  · congr 1
    refine sum_congr rfl (fun q _ => sum_congr rfl fun p hp => ?_)
    exact pair z hz p q (hA p (mem_filter.mp hp).1)

theorem aggregate (r : Finset ℂ) (w : ℂ → ℝ) (line : ∀ z ∈ r, z.re = 1/2)
    (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) :
    (∑ z ∈ r, w z * ‖primePolynomial A z‖^2) - (∑ z ∈ r, w z) * diagonal A =
      2 * ∑ q ∈ A, ∑ p ∈ A with q < p, log q * (log p *
        ((∑ z ∈ r, (w z : ℂ) * ((p : ℂ)^z / (q : ℂ)^z)).re / (p : ℝ))) := by
  rw [Finset.sum_mul, ←sum_sub_distrib]
  let f := fun z : ℂ => fun q p : ℕ =>
    log q * (log p * (((w z : ℂ) * ((p : ℂ)^z / (q : ℂ)^z)).re / (p : ℝ)))
  calc
    _ = ∑ z ∈ r, 2 * ∑ q ∈ A, ∑ p ∈ A with q < p, f z q p := by
      refine sum_congr rfl fun z hz => ?_
      rw [expand z (line z hz) A hA,mul_add,add_sub_cancel_left,mul_left_comm (w z)]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun q _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun p _ => ?_
      simp only [f,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      ring
    _ = _ := by
      rw [←mul_sum,sum_comm]
      congr 1
      refine sum_congr rfl fun q _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      simp only [f,Complex.re_sum,mul_sum,Finset.sum_div]

end PrimeZeroExpansion

open OMA.S_mo_515349 Real Finset
open PrimeZeroExpansion

theorem OMA.solution : OMA.R_mo_515349_R1.H4 := by
  intro T _
  let h := finite_zeros T
  refine ⟨h,?_⟩
  intro A hA
  rw [aggregate h.toFinset OMA.S_mo_515349.multiplicity
    (fun z hz => (h.mem_toFinset.mp hz).1) A hA,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  have pl := log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast (hA p (mem_filter.mp hp).1).one_le)
  have ql := log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast (hA q hq).one_le)
  rw [abs_mul,abs_mul,abs_div,abs_of_nonneg pl,abs_of_nonneg ql,
    abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (Nat.cast_nonneg _)) pl) ql
