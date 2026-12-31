import OMAReductions.R_CongruentNumber_Tunnell_odd_converse_R3_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_converse_R3_H2_R1_H1_R1_H1_R1_H2_R1

open WeierstrassCurve

def H1 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → Squarefree n → Odd n →
    ∃ L : ℂ → ℂ, (∀ s, AnalyticAt ℂ L s) ∧
      (∀ s : ℂ, 3 / 2 < s.re → L s =
        (⟨0, 0, 0, -(n : ℚ)^2, 0⟩ : Affine ℚ).LSeries s) ∧
      ((n % 8 = 5 ∨ n % 8 = 7) → L 1 = 0)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 300 → Squarefree n → Odd n →
    ∃ L : ℂ → ℂ, (∀ s, AnalyticAt ℂ L s) ∧
      (∀ s : ℂ, 3 / 2 < s.re → L s =
        (⟨0, 0, 0, -(n : ℚ)^2, 0⟩ : Affine ℚ).LSeries s) ∧
      ((n % 8 = 5 ∨ n % 8 = 7) → L 1 = 0)

theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_odd_converse_R3_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 300
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_CongruentNumber_Tunnell_odd_converse_R3_H2_R1_H1_R1_H1_R1_H2_R1
