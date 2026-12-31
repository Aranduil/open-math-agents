import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R1_H2_R1

/-!
Split H1 at e = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)

def H1 : Prop :=
  ∀ e : ℕ, e ≤ 300 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 = e → e % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    3 ∣ padicValNat 2 n → 13 ∣ n → 7 ∣ n →
    (∀ d ∈ ({9, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
      103, 107, 109, 113, 127, 131, 137, 139, 149, 157, 163, 167, 179, 181, 191, 193, 197, 199,
      211, 223, 227, 229, 233, 241, 251, 257, 263, 269, 271, 277, 281, 293, 307, 311, 313, 317,
      331, 337, 347, 349, 359, 373, 379, 383, 389, 397} : Finset ℕ),
      ¬ d ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ e : ℕ, 300 < e → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 = e → e % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    3 ∣ padicValNat 2 n → 13 ∣ n → 7 ∣ n →
    (∀ d ∈ ({9, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
      103, 107, 109, 113, 127, 131, 137, 139, 149, 157, 163, 167, 179, 181, 191, 193, 197, 199,
      211, 223, 227, 229, 233, 241, 251, 257, 263, 269, 271, 277, 281, 293, 307, 311, 313, 317,
      331, 337, 347, 349, 359, 373, 379, 383, 389, 397} : Finset ℕ),
      ¬ d ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2 e
  by_cases h : e ≤ 300
  · exact h1 e h
  · exact h2 e (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R1_H2_R1_H1_R1
