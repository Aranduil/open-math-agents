import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at b = 450.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ b q : ℕ, 300 < b → b ≤ 450 → q ∈ (2 ^ b + 1).primeFactors → ¬ q ∣ b →
    ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∃ k : ℕ, padicValNat 2 n = q ^ (k + 1) * b) →
      ((2 ^ (padicValNat 2 n) + 1).primeFactors.filter
        (fun p => q ^ 2 ∣ p - 1)).card ≤ C

def H2 : Prop :=
  ∀ b q : ℕ, 450 < b → b ≤ 600 → q ∈ (2 ^ b + 1).primeFactors → ¬ q ∣ b →
    ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∃ k : ℕ, padicValNat 2 n = q ^ (k + 1) * b) →
      ((2 ^ (padicValNat 2 n) + 1).primeFactors.filter
        (fun p => q ^ 2 ∣ p - 1)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 b q hlo hhi
  by_cases h : b ≤ 450
  · exact h1 b q hlo h
  · exact h2 b q (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
