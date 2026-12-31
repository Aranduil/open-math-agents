import OMAReductions.R_Erdos1003_erdos_1003_R2_H2_R1
import Mathlib

/-!
Threshold split for H1 of Erdos1003.erdos_1003.R2.H2.R1 at N = 963.
For N ≤ 963 the tuple a = 964, b = 1275, g = 160, x = 3, y = 4, d = 31, t = 10 works:
φ 964 = 480 = 160 * 3, φ 1275 = 640 = 160 * 4, 964 * 4 = 1275 * 3 + 31,
1275 = 964 + 1 + 31 * 10, and 41, 31 are primes prime to 964 and 1275 respectively.
The leftover is the same statement for N > 963.
-/

namespace OMA.R_Erdos1003_erdos_1003_R2_H2_R1_H1_R1

open scoped Nat

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 963 → ∃ a b g x y d t : ℕ,
    N < a ∧ φ a = g * x ∧ φ b = g * y ∧ Nat.Coprime x y ∧
    0 < d ∧ a * y = b * x + d ∧ b = a + 1 + d * t ∧
    (y * t + 1).Prime ∧ (x * t + 1).Prime ∧
    Nat.Coprime a (y * t + 1) ∧ Nat.Coprime b (x * t + 1)

def H2 : Prop :=
  ∀ N : ℕ, 963 < N → ∃ a b g x y d t : ℕ,
    N < a ∧ φ a = g * x ∧ φ b = g * y ∧ Nat.Coprime x y ∧
    0 < d ∧ a * y = b * x + d ∧ b = a + 1 + d * t ∧
    (y * t + 1).Prime ∧ (x * t + 1).Prime ∧
    Nat.Coprime a (y * t + 1) ∧ Nat.Coprime b (x * t + 1)

theorem H1_holds : H1 := by
  intro N hN
  refine ⟨964, 1275, 160, 3, 4, 31, 10, by omega, ?_, ?_, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · decide +kernel
  · decide +kernel

theorem main : H1 → H2 → OMA.R_Erdos1003_erdos_1003_R2_H2_R1.H1 := by
  intro h1 h2 N
  rcases Nat.lt_or_ge 963 N with h | h
  · exact h2 N h
  · exact h1 N h

end OMA.R_Erdos1003_erdos_1003_R2_H2_R1_H1_R1
