import OMAReductions.R_mo_239499_R2_H1_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1

/-!
Bisect H1 band (2262, 4524] at d = 3393.
-/

namespace OMA.R_mo_239499_R2_H1_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ d : ℕ, 2262 < d → d ≤ 3393 → d % 4 = 2 →
    ∀ p q : ℕ, p.Prime → q.Prime → p ∣ 2 ^ d + 1 → q ∣ 2 ^ d + 1 →
      73 < p → p ≤ q → d = orderOf ((2 : ZMod p), (2 : ZMod q)) / 2 →
        ∀ n : ℕ, n % 2 = 1 → 2 * d ∣ n ^ 2 + 3 → p * q ≠ 4 + n ^ 2

def H2 : Prop :=
  ∀ d : ℕ, 3393 < d → d ≤ 4524 → d % 4 = 2 →
    ∀ p q : ℕ, p.Prime → q.Prime → p ∣ 2 ^ d + 1 → q ∣ 2 ^ d + 1 →
      73 < p → p ≤ q → d = orderOf ((2 : ZMod p), (2 : ZMod q)) / 2 →
        ∀ n : ℕ, n % 2 = 1 → 2 * d ∣ n ^ 2 + 3 → p * q ≠ 4 + n ^ 2

theorem main : H1 → H2 → OMA.R_mo_239499_R2_H1_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 d hlo hhi
  by_cases h : d ≤ 3393
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_239499_R2_H1_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1
