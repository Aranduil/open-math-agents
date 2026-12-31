import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H2_R2_H2_R1_H2_R1

/-!
Refine H2 at b = 1200.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ b q : ℕ, 600 < b → b ≤ 1200 → ∃ C : ℕ, ∀ e n : ℕ, q ∈ (2 ^ b + 1).primeFactors → ¬ q ∣ b →
    Erdos1052.IsUnitaryPerfect n → padicValNat 2 n = q ^ (e + 1) * b →
    (n.primeFactors.filter (fun p => q ∣ p - 1)).card ≤ C

def H2 : Prop :=
  ∀ b q : ℕ, 1200 < b → ∃ C : ℕ, ∀ e n : ℕ, q ∈ (2 ^ b + 1).primeFactors → ¬ q ∣ b →
    Erdos1052.IsUnitaryPerfect n → padicValNat 2 n = q ^ (e + 1) * b →
    (n.primeFactors.filter (fun p => q ∣ p - 1)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 b q hlo
  by_cases h : b ≤ 1200
  · exact h1 b q hlo h
  · exact h2 b q (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1
