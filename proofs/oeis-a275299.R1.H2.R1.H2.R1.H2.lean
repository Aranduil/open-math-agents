import OMAReductions.R_oeis_a275299_R1_H2_R1_H2_R1

/-!
# Moving the boundary of a binary quadratic form

We follow the norm rotation suggested in the reduction by @retiredrats,
using the boundary formulation of @billylubanski. Choose the sign of the
first input coordinate before applying the multiplier. The two output
coordinates are then nonnegative, and the absolute value of the first
inverse coordinate determines the input on the fixed norm level.

Source: https://oeis.org/A275299
Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a275299.R1.H2.R1.H2.R1.lean
-/

namespace BoundaryRotation

private lemma rotate {p A B M d u w : ℤ} (hp : Prime p) (pos : 0 < p)
    (ha : 1 ≤ A) (ap : A ≤ p) (hb : 1 ≤ B) (bp : B ≤ p)
    (nd : ¬ p ∣ B) (norm : A^2 + 2*B^2 = p^2) (div : p ∣ M)
    (large : d^2 + 2*(p*d)^2 ≤ M) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (eq : u^2 + 2*w^2 = M) (lt : u < d) :
    ∃ s t : ℤ, d ≤ s ∧ 0 ≤ t ∧ s^2 + 2*t^2 = M ∧ |A*s - 2*B*t| = p*u := by
  have hpd : 0 ≤ p*d := mul_nonneg pos.le (by omega)
  have hwd : p*d ≤ w := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr lt) (show 0 < d+u by omega),
      mul_pos (sub_pos.mpr h) (show 0 < p*d+w by omega)]
  have hdv : p ∣ (A*w - B*u)*(A*w + B*u) := by
    rw [show (A*w - B*u)*(A*w + B*u) = p*(p*w^2) - B^2*M by
          linear_combination w^2 * norm - B^2 * eq]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right div _)
  obtain ⟨x, hx, hxv⟩ : ∃ x : ℤ, |x| = u ∧ p ∣ A*w - B*x := by
    rcases hp.dvd_or_dvd hdv with h|h
    · exact ⟨u, abs_of_nonneg hu, h⟩
    · exact ⟨-u, by rw [abs_neg, abs_of_nonneg hu], by simpa using h⟩
  have hx2 : x^2 + 2*w^2 = M := by rw [← eq, ← hx, sq_abs]
  have hds : p ∣ 2*B*w + A*x := by
    suffices h : p ∣ B*(2*B*w + A*x) from (hp.dvd_or_dvd h).resolve_left nd
    rw [show B*(2*B*w + A*x) = p*(p*w) - A*(A*w - B*x) by
          linear_combination w * norm]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hxv _)
  obtain ⟨s, hs⟩ := hds
  obtain ⟨t, ht⟩ := hxv
  have xu : -u ≤ x ∧ x ≤ u := abs_le.mp hx.le
  have hs' : d ≤ s := by
    apply le_of_mul_le_mul_left _ pos
    have aux := mul_le_mul ap lt.le hu pos.le
    nlinarith only [hs, hwd, aux, mul_le_mul_of_nonneg_left xu.1 (by omega : 0 ≤ A),
      mul_le_mul_of_nonneg_right hb hw]
  have ht' : 0 ≤ t := by
    apply le_of_mul_le_mul_left _ pos
    have aux := mul_le_mul bp lt.le hu pos.le
    nlinarith only [ht, hwd, aux, mul_le_mul_of_nonneg_left xu.2 (by omega : 0 ≤ B),
      mul_le_mul_of_nonneg_right ha hw]
  refine ⟨s,t,hs',ht',?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 pos.ne')
    calc
      p^2 * (s^2 + 2*t^2) = (p*s)^2 + 2*(p*t)^2 := by ring
      _ = (A^2 + 2*B^2) * (x^2 + 2*w^2) := by rw [← hs, ← ht]; ring
      _ = p^2 * M := by rw [norm, hx2]
  · have inv : A*s - 2*B*t = p*x := by
      apply mul_left_cancel₀ pos.ne'
      calc
        p * (A*s - 2*B*t) = A*(p*s) - 2*B*(p*t) := by ring
        _ = (A^2 + 2*B^2) * x := by rw [← hs, ← ht]; ring
        _ = p*(p*x) := by rw [norm]; ring
    rw [inv, abs_mul, abs_of_pos pos, hx]

end BoundaryRotation

theorem OMA.solution : OMA.R_oeis_a275299_R1_H2_R1_H2_R1.H2 := by
  classical
  intro p A B M d hp ha ap hb bp norm div large S
  have toImage (v : ℕ × ℕ) (hv : v ∈ S) :
      ∃ y : ℕ × ℕ, (y.1^2 + 2*y.2^2 = M ∧ d ≤ y.1) ∧
        |(A : ℤ)*y.1 - 2*(B : ℤ)*y.2| = (p : ℤ)*v.1 := by
    obtain ⟨he, hlt⟩ := hv
    have nd : ¬ (p : ℤ) ∣ (B : ℤ) := by
      exact fun h => Nat.not_dvd_of_pos_of_lt hb bp (Int.natCast_dvd_natCast.mp h)
    obtain ⟨s,t,hs,ht,hn,hr⟩ := BoundaryRotation.rotate
      (M := M) (d := d) (A := A) (u := v.1) (w := v.2)
      (Nat.prime_iff_prime_int.mp hp) (by omega) (by omega) (by omega)
      (by omega) (by omega) nd (by exact_mod_cast norm) (by exact_mod_cast div)
      (by exact_mod_cast large) (by omega) (by omega) (by exact_mod_cast he) (by omega)
    refine ⟨(s.toNat,t.toNat), ⟨?_, by dsimp; omega⟩, ?_⟩
    · change s.toNat^2 + 2*t.toNat^2 = M
      zify
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ s), Int.toNat_of_nonneg ht]
      exact hn
    · dsimp
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ s), Int.toNat_of_nonneg ht]
      exact hr
  choose! f hf using toImage
  refine ⟨f, ?_, fun v hv => (hf v hv).1⟩
  intro v hv w hw h
  have h₁ := (hf v hv).2
  rw [h, (hf w hw).2] at h₁
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have e : v.1 = w.1 := by exact_mod_cast (mul_left_cancel₀ hp0 h₁).symm
  have ev := hv.1
  rw [e] at ev
  exact Prod.ext e (by nlinarith [hw.1])
