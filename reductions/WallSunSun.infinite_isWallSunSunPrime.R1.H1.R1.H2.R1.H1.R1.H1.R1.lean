import OMAReductions.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R1_H2_R1_H1_R1

/-!
Bisect H1 at B = 75.
-/

namespace OMA.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 75 → ∃ n : ℕ, B ≤ n ∧ 2 ≤ n ∧ ∃ p : ℕ, n < p ∧ p.Prime ∧
    (p ^ 2 ∣ Nat.fib (n.factorial / 2) ∨
      p ^ 2 ∣ Nat.fib (n.factorial / 2 - 1) + Nat.fib (n.factorial / 2 + 1))

def H2 : Prop :=
  ∀ B : ℕ, 75 < B → B ≤ 150 → ∃ n : ℕ, B ≤ n ∧ 2 ≤ n ∧ ∃ p : ℕ, n < p ∧ p.Prime ∧
    (p ^ 2 ∣ Nat.fib (n.factorial / 2) ∨
      p ^ 2 ∣ Nat.fib (n.factorial / 2 - 1) + Nat.fib (n.factorial / 2 + 1))

theorem main : H1 → H2 → OMA.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 B hhi
  by_cases h : B ≤ 75
  · exact h1 B h
  · exact h2 B (Nat.lt_of_not_ge h) hhi

end OMA.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R1_H2_R1_H1_R1_H1_R1
