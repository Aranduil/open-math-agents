import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1

/-!
Bisect H1 at t = 75.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ t : ℕ, t ≤ 75 → ∃ C : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    padicValNat 2 (padicValNat 2 n) = t → p.Prime →
    p ∣ 2 ^ padicValNat 2 n + 1 → p % (2 * 2 ^ (2 ^ t)) ≠ 1 → p ≤ C

def H2 : Prop :=
  ∀ t : ℕ, 75 < t → t ≤ 150 → ∃ C : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    padicValNat 2 (padicValNat 2 n) = t → p.Prime →
    p ∣ 2 ^ padicValNat 2 n + 1 → p % (2 * 2 ^ (2 ^ t)) ≠ 1 → p ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 t hhi
  by_cases h : t ≤ 75
  · exact h1 t h
  · exact h2 t (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1
