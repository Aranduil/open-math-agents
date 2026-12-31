import OMAReductions.R_SatoTateConjecture_satoTate_conjecture_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
-- The orthogonality computation is by @Shoomie, from
-- https://github.com/lefttosolve2/open-math-agents/blob/cbcf2f00c086e657aadb84aa62ec5db9d062b62b/reductions/arxiv-2301.12823.R1.lean#L393-L453

open Filter
open scoped Topology
namespace PrimeChange
lemma integral_chebyshev_U_satoTate_pos (m : ℕ) (hm : 1 ≤ m) :
    ∫ t in (0 : ℝ)..1,
      (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos (Real.pi * t)) *
        (2 * Real.sin (Real.pi * t) ^ 2) = 0 := by
  have hident : ∀ t : ℝ,
      (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos (Real.pi * t)) *
        (2 * Real.sin (Real.pi * t) ^ 2) =
      Real.cos ((m : ℝ) * Real.pi * t) - Real.cos (((m + 2 : ℕ) : ℝ) * Real.pi * t) := by
    intro t
    have hU := Polynomial.Chebyshev.U_real_cos (θ := Real.pi * t) (n := (m : ℤ))
    have hstep :
        (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos (Real.pi * t)) *
          (2 * Real.sin (Real.pi * t) ^ 2) =
        2 * Real.sin (((m : ℤ) + 1) * (Real.pi * t)) * Real.sin (Real.pi * t) := by
      calc (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos (Real.pi * t)) *
            (2 * Real.sin (Real.pi * t) ^ 2)
          = 2 * ((Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos (Real.pi * t)) *
              Real.sin (Real.pi * t)) * Real.sin (Real.pi * t) := by ring
        _ = 2 * Real.sin (((m : ℤ) + 1) * (Real.pi * t)) * Real.sin (Real.pi * t) := by rw [hU]
    rw [hstep]
    have hA : ((m : ℝ) * Real.pi * t) = (((m : ℤ) + 1) * (Real.pi * t)) - (Real.pi * t) := by
      push_cast; ring
    have hB : (((m + 2 : ℕ) : ℝ) * Real.pi * t) = (((m : ℤ) + 1) * (Real.pi * t)) + (Real.pi * t) := by
      push_cast; ring
    rw [hA, hB, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hident]
  have hderiv : ∀ t : ℝ,
      HasDerivAt
        (fun x : ℝ =>
          Real.sin ((m : ℝ) * Real.pi * x) / ((m : ℝ) * Real.pi) -
          Real.sin (((m + 2 : ℕ) : ℝ) * Real.pi * x) / (((m + 2 : ℕ) : ℝ) * Real.pi))
        (Real.cos ((m : ℝ) * Real.pi * t) - Real.cos (((m + 2 : ℕ) : ℝ) * Real.pi * t)) t := by
    intro t
    have hm_pos : (0 : ℝ) < (m : ℝ) * Real.pi := mul_pos (Nat.cast_pos.2 hm) Real.pi_pos
    have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) * Real.pi :=
      mul_pos (Nat.cast_pos.2 (by omega)) Real.pi_pos
    have hd1 : HasDerivAt (fun x : ℝ => Real.sin ((m : ℝ) * Real.pi * x) / ((m : ℝ) * Real.pi))
        (Real.cos ((m : ℝ) * Real.pi * t)) t := by
      have h1 := (Real.hasDerivAt_sin ((m : ℝ) * Real.pi * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul ((m : ℝ) * Real.pi))
      simpa [mul_div_cancel_right₀ _ hm_pos.ne'] using h1.div_const ((m : ℝ) * Real.pi)
    let c : ℝ := ((m + 2 : ℕ) : ℝ) * Real.pi
    have hc : c ≠ 0 := hm2_pos.ne'
    have hlin2 : HasDerivAt (fun x : ℝ => c * x) c t := by
      simpa [mul_one] using (hasDerivAt_id t).const_mul c
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (c * x)) (Real.cos (c * t) * c) t :=
      (Real.hasDerivAt_sin (c * t)).comp t hlin2
    have hd2 : HasDerivAt
        (fun x : ℝ =>
          Real.sin (((m + 2 : ℕ) : ℝ) * Real.pi * x) / (((m + 2 : ℕ) : ℝ) * Real.pi))
        (Real.cos (((m + 2 : ℕ) : ℝ) * Real.pi * t)) t := by
      have hd2' := h2.div_const c
      rw [mul_div_cancel_right₀ _ hc] at hd2'
      exact hd2'
    exact hd1.sub hd2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  have hsin1 : Real.sin ((m : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi m
  have hsin2 : Real.sin (((m + 2 : ℕ) : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi (m + 2)
  simp only [mul_one, mul_zero, Real.sin_zero, zero_div, sub_self, hsin1, hsin2]

/-- For finitely many exceptional primes the entire correction to the
unnormalized sums has a finite limit, regardless of the values there. -/
lemma change_at_finitely_many {x y : ℕ → ℝ} (e : ∀ᶠ p : ℕ in atTop, p.Prime → x p = y p)
    (f : ℝ → ℝ) (L : ℝ)
    (h : Tendsto (fun N : ℕ => (∑ p ∈ Nat.primesBelow N, f (x p)) /
      ((Nat.primesBelow N).card : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ => (∑ p ∈ Nat.primesBelow N, f (y p)) /
      ((Nat.primesBelow N).card : ℝ)) atTop (𝓝 L) := by
  let d := fun p : ℕ => if p.Prime then f (y p) - f (x p) else 0
  have fin : Summable d := by
    rw [← Nat.cofinite_eq_atTop] at e
    apply summable_of_hasFiniteSupport
    refine Set.Finite.subset e fun p hn hxy => hn ?_
    by_cases hp : p.Prime
    · simp [d, hp, hxy hp]
    · simp [d, hp]
  have big : Tendsto (fun N : ℕ => ((Nat.primesBelow N).card : ℝ)) atTop atTop := by
    simp only [Nat.primesBelow_card_eq_primeCounting']
    exact tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting'
  have t := (fin.hasSum.tendsto_sum_nat.div_atTop big).add h
  rw [zero_add] at t
  refine t.congr fun N => ?_
  have hd : ∑ p ∈ Finset.range N, d p = ∑ p ∈ Nat.primesBelow N, (f (y p) - f (x p)) := by
    rw [Nat.primesBelow, Finset.sum_filter]
  rw [hd, Finset.sum_sub_distrib, sub_div, sub_add_cancel]

end PrimeChange

theorem OMA.solution :
    OMA.R_SatoTateConjecture_satoTate_conjecture_R2_H2_R1_H2_R1.H4 := by
  intro x y e h k hk
  let F : ℝ → ℝ := fun t => (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval t
  have hF := h F (by unfold F; fun_prop)
  have h0 : (∫ t in (0 : ℝ)..1, F (Real.cos (Real.pi * t)) *
      (2 * Real.sin (Real.pi * t) ^ 2)) = 0 :=
    PrimeChange.integral_chebyshev_U_satoTate_pos k hk
  rw [h0] at hF
  exact PrimeChange.change_at_finitely_many e F 0 hF
