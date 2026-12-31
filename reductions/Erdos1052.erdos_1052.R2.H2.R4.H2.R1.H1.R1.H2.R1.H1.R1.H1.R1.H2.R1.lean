import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at j = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ j B : ℕ, 150 < j → j ≤ 300 → j ≤ 300 → {p : ℕ | p.Prime ∧ Odd p ∧ 7 ≤ p ∧
    Nat.Prime ((2 ^ p + 1) / 3) ∧
    ∃ m : ℕ, Odd m ∧ Nat.Coprime ((2 ^ p + 1) / 3) m ∧
      (2 ^ (p - 2) + 1) / 3 ∣ m ∧
      (∀ r ∈ m.primeFactors, m.factorization r ≤ 1 + B.factorization r) ∧
      ((2 ^ (p - 2) + 1) / 3) * (∏ q ∈ m.primeFactors, (1 + q) ^ m.factorization q) =
        2 ^ (j + p - 4) * m}.Finite

def H2 : Prop :=
  ∀ j B : ℕ, 300 < j → j ≤ 300 → {p : ℕ | p.Prime ∧ Odd p ∧ 7 ≤ p ∧
    Nat.Prime ((2 ^ p + 1) / 3) ∧
    ∃ m : ℕ, Odd m ∧ Nat.Coprime ((2 ^ p + 1) / 3) m ∧
      (2 ^ (p - 2) + 1) / 3 ∣ m ∧
      (∀ r ∈ m.primeFactors, m.factorization r ≤ 1 + B.factorization r) ∧
      ((2 ^ (p - 2) + 1) / 3) * (∏ q ∈ m.primeFactors, (1 + q) ^ m.factorization q) =
        2 ^ (j + p - 4) * m}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 j B hlo
  by_cases h : j ≤ 300
  · exact h1 j B hlo h
  · exact h2 j B (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
