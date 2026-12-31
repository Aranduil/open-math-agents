import OMAReductions.R_oeis_a064237_R1_H2_R1_H1_R1

/-!
The witness m = 281, from the Wilson prime 563, works for every B < 281.
The half-factorial congruence is classified through m = 300 even without
imposing primality of 2m+1. The two residues at the next power certify
that the square dividing 562! + 1 is exact at 563.
-/

namespace HalfFactorial

theorem classify : ∀ m : ℕ, m ≤ 300 → 2 ≤ m →
    (((m + m + 1 : ℕ) : ℤ) ^ 2 ∣
      (-1 : ℤ) ^ m * (4 ^ m * (m.factorial : ℤ)) ^ 2 + 1 ↔
        m = 2 ∨ m = 6 ∨ m = 281) := by decide +kernel

theorem lift :
    (4^281 * Nat.factorial 281 + 1) % 563^3 = 145 * 563^2 ∧
    (Nat.factorial 562 + 1) % 563^3 = 290 * 563^2 := by decide +kernel

theorem cutoff (B : ℕ) :
    (∃ m : ℕ, B < m ∧ m ≤ 300 ∧ 2 ≤ m ∧ (m + m + 1).Prime ∧
      ((m + m + 1 : ℕ) : ℤ) ^ 2 ∣
        (-1 : ℤ) ^ m * (4 ^ m * (m.factorial : ℤ)) ^ 2 + 1) ↔ B < 281 := by
  constructor
  · rintro ⟨m, hm, hu, hlo, _, hw⟩
    have := (classify m hu hlo).mp hw
    omega
  · intro h
    exact ⟨281, h, by decide, by decide, by decide +kernel,
      (classify 281 (by decide) (by decide)).mpr (Or.inr (Or.inr rfl))⟩

end HalfFactorial

theorem OMA.solution : OMA.R_oeis_a064237_R1_H2_R1_H1_R1.H1 := by
  intro B hb
  obtain ⟨m, h, _, hlo, hp, hw⟩ := (HalfFactorial.cutoff B).mpr (by omega)
  exact ⟨m, h, hlo, hp, hw⟩
