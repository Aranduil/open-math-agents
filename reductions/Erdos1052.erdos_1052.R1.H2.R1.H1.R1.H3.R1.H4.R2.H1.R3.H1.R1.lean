import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R3

/-!
Split H1 at n = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R3_H1_R1

open Finset Nat

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Erdos1052.IsUnitaryPerfect n → ¬3∣n →
    ∀ S : Finset ℕ, (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    padicValNat 2 n ≤ 19 ∨
    (7 ≤ S.card ∧ ∀ U : Finset ℕ, U⊆S → U.card=6 → 1/1000 < ∑ p∈S \ U,1/(p:ℚ))

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Erdos1052.IsUnitaryPerfect n → ¬3∣n →
    ∀ S : Finset ℕ, (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    padicValNat 2 n ≤ 19 ∨
    (7 ≤ S.card ∧ ∀ U : Finset ℕ, U⊆S → U.card=6 → 1/1000 < ∑ p∈S \ U,1/(p:ℚ))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R3.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R3_H1_R1
