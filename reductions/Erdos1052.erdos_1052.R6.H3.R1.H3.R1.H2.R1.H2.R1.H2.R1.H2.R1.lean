import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at t = 1200.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ t q : ℕ, 600 < t → t ≤ 1200 → q.Prime → ∃ e : ℕ, ∀ n u : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ 3 ∣ n → Odd u → padicValNat 2 n = 2 ^ t * u → u.factorization q ≤ e

def H2 : Prop :=
  ∀ t q : ℕ, 1200 < t → q.Prime → ∃ e : ℕ, ∀ n u : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ 3 ∣ n → Odd u → padicValNat 2 n = 2 ^ t * u → u.factorization q ≤ e

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 t q hlo
  by_cases h : t ≤ 1200
  · exact h1 t q hlo h
  · exact h2 t q (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
