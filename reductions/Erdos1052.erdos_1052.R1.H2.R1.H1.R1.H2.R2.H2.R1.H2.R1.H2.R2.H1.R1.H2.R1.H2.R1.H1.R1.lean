import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (606, 1212] at t = 909.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ t : ℕ, 606 < t → t ≤ 909 → t ∉ ([25, 29, 31, 38, 40, 50, 59, 66, 67, 70, 71, 74] : List ℕ) →
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    (∀ p ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) →
    (∀ l : ℕ, l.Prime → l ≠ 2 → l ≤ 131 → ¬ l ∣ padicValNat 2 n) →
    (n.factorization 23).factorization 2 = t → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ t : ℕ, 909 < t → t ≤ 1212 → t ∉ ([25, 29, 31, 38, 40, 50, 59, 66, 67, 70, 71, 74] : List ℕ) →
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    (∀ p ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) →
    (∀ l : ℕ, l.Prime → l ≠ 2 → l ≤ 131 → ¬ l ∣ padicValNat 2 n) →
    (n.factorization 23).factorization 2 = t → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 t hlo hhi
  by_cases h : t ≤ 909
  · exact h1 t hlo h
  · exact h2 t (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1
