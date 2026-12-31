import OMAReductions.R_oeis_a060464_R2_H1_R1_H1_R1_H1_R1

/-!
Reconstruct two integer cubes from their sum parameter and discriminant.

Write d = 2a + 1. A square root of 3(4t - d²) is divisible by 3,
and its quotient by 3 must be odd by reduction modulo 4.
Writing that quotient as 2b + 1 gives the sum and difference of
the required integers, so no division in the final identity is needed.
-/

theorem OMA.solution : OMA.R_oeis_a060464_R2_H1_R1_H1_R1_H1_R1.H1 := by
  rintro d t ⟨a, rfl⟩ ⟨z, hz⟩
  have hdiv : 3 ∣ z * z := ⟨_, hz.symm⟩
  obtain ⟨u, rfl⟩ := (Int.prime_three.dvd_or_dvd hdiv).elim id id
  rcases Int.even_or_odd u with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · ring_nf at hz
    omega
  · have ht : t = a ^ 2 + a + 3 * b ^ 2 + 3 * b + 1 := by
      linarith only [hz]
    refine ⟨a + b + 1, a - b, by ring, ?_⟩
    rw [ht]
    ring
