import OMAReductions.R_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1_H1_R1

/-!
Bisect H1 band [4, 304] at r = 154.
-/

namespace OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1_H1_R1_H1_R1

open Finset SimpleGraph Filter Asymptotics
open scoped Classical

def H1 : Prop :=
  ∀ r : ℕ, 4 ≤ r → r ≤ 154 → Even r → ∀ ε : ℝ, 0 < ε →
    ∃ (q : ℕ) (H : SimpleGraph (Fin q)), 0 < q ∧ H.IsRegularOfDegree r ∧
      (∃ A B, H.IsBipartiteWith A B) ∧
      (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (2 - 2 / (r : ℝ) + ε)

def H2 : Prop :=
  ∀ r : ℕ, 154 < r → r ≤ 304 → Even r → ∀ ε : ℝ, 0 < ε →
    ∃ (q : ℕ) (H : SimpleGraph (Fin q)), 0 < q ∧ H.IsRegularOfDegree r ∧
      (∃ A B, H.IsBipartiteWith A B) ∧
      (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (2 - 2 / (r : ℝ) + ε)

theorem main : H1 → H2 → OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 r hlo hhi
  by_cases h : r ≤ 154
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1_H1_R1_H1_R1
