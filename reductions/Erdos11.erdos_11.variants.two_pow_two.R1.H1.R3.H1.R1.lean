import OMAReductions.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R3

/-!
Split H1 at n = 300.
-/

namespace OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R3_H1_R1

open Nat

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 →
    ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 →
    ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R3.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R3_H1_R1
