import OMAReductions.R_CongruentNumber_Tunnell_odd_R1_H3_R2_H3_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R1_H3_R2_H3_R1_H1_R1

open CongruentNumber

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → Squarefree n → Odd n → (n % 8 = 1 ∨ n % 8 = 3) →
    ∀ L : ℂ → ℂ, Differentiable ℂ L →
      (∀ s : ℂ, 2 < s.re → L s = (⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).LSeries s) →
      (L 1 = 0 ↔ 2 * (CongruentNumber.A n).ncard = (CongruentNumber.B n).ncard)

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → Squarefree n → Odd n → (n % 8 = 1 ∨ n % 8 = 3) →
    ∀ L : ℂ → ℂ, Differentiable ℂ L →
      (∀ s : ℂ, 2 < s.re → L s = (⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).LSeries s) →
      (L 1 = 0 ↔ 2 * (CongruentNumber.A n).ncard = (CongruentNumber.B n).ncard)

theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_odd_R1_H3_R2_H3_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_CongruentNumber_Tunnell_odd_R1_H3_R2_H3_R1_H1_R1
