import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H2_R1_H2_R1

/-!
Split H2 at e = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def H1 : Prop :=
  ∀ e : ℕ, e ≤ 300 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 19 ∣ n → 31 ∣ n →
    ¬ 37 ∣ n → ¬ 61 ∣ n → ¬ 127 ∣ n → ¬ 151 ∣ n → 223 ∣ n → ¬ 1783 ∣ n →
    n.factorization 257 = e →
    (∀ d ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83,
      89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 157, 163, 173, 179,
      191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 257, 263, 269, 271, 277,
      281, 283, 307, 313, 317, 331, 347, 353, 359, 367, 373, 379, 383, 389, 397} : Finset ℕ),
      ¬ d ∣ padicValNat 2 n) →
    ¬ 61 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ e : ℕ, 300 < e → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 19 ∣ n → 31 ∣ n →
    ¬ 37 ∣ n → ¬ 61 ∣ n → ¬ 127 ∣ n → ¬ 151 ∣ n → 223 ∣ n → ¬ 1783 ∣ n →
    n.factorization 257 = e →
    (∀ d ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83,
      89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 157, 163, 173, 179,
      191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 257, 263, 269, 271, 277,
      281, 283, 307, 313, 317, 331, 347, 353, 359, 367, 373, 379, 383, 389, 397} : Finset ℕ),
      ¬ d ∣ padicValNat 2 n) →
    ¬ 61 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 e
  by_cases h : e ≤ 300
  · exact h1 e h
  · exact h2 e (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1
