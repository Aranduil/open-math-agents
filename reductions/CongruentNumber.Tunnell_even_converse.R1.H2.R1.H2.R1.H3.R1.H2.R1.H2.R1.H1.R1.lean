import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-!
Bisect H1 band (367, 734] at m = 550.
-/

namespace OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 367 < m → m ≤ 550 → Squarefree m → m % 4 = 3 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -(((2 * m : ℕ) : ℚ) ^ 2), 0⟩
    (∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
      (1 : WithTop ℤ) ≤ meromorphicOrderAt L 1) →
    ∃ P : E.Point, ∀ k : ℤ, k ≠ 0 → k • P ≠ 0

def H2 : Prop :=
  ∀ m : ℕ, 550 < m → m ≤ 734 → Squarefree m → m % 4 = 3 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -(((2 * m : ℕ) : ℚ) ^ 2), 0⟩
    (∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
      (1 : WithTop ℤ) ≤ meromorphicOrderAt L 1) →
    ∃ P : E.Point, ∀ k : ℤ, k ≠ 0 → k • P ≠ 0

theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 550
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
