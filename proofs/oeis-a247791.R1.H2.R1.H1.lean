import OMAReductions.R_oeis_a247791_R1_H2_R1
import Mathlib

theorem OMA.solution :
    OMA.R_oeis_a247791_R1_H2_R1.H1 := by
  have hcheck : ∀ r ∈ Finset.range 32,
      ¬ ((2 ∣ r * r + 1) ∧ ((r * r + 1) / 2).Prime ∧
        (∑ d ∈ (∑ e ∈ (r * r).divisors, e).divisors, d).Prime) := by
    decide +kernel
  rintro q hle hq ⟨r, hr⟩ hpr
  exfalso
  have hq2 := hq.two_le
  have hr_eq : r * r + 1 = 2 * q := by omega
  have hr32 : r < 32 := by nlinarith
  have hdvd : 2 ∣ r * r + 1 := ⟨q, hr_eq⟩
  have hq_eq : (r * r + 1) / 2 = q := by omega
  exact hcheck r (Finset.mem_range.mpr hr32) ⟨hdvd, by rwa [hq_eq], by rwa [← hr]⟩
