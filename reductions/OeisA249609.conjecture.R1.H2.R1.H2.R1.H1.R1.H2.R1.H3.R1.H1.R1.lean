import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1

/-!
Split H1 at t = 300.
-/

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1

open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1
open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ t : ℕ, t ≤ 300 → t % 90 ∈ ([23, 41, 77] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (340200 * t + 295385)),
      OeisA249609.isEvil ((2 ^ (340200 * t + 295385)).choose k) = true

def H2 : Prop :=
  ∀ t : ℕ, 300 < t → t % 90 ∈ ([23, 41, 77] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (340200 * t + 295385)),
      OeisA249609.isEvil ((2 ^ (340200 * t + 295385)).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 t
  by_cases h : t ≤ 300
  · exact h1 t h
  · exact h2 t (Nat.lt_of_not_ge h)

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
