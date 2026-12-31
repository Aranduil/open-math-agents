import OMAReductions.R_oeis_a396018_R1_H2_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_oeis_a396018_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a396018

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 75 → 18 < n → n < k →
    ∀ a b : ℕ, IsLeast {m : ℕ | IsWitness n m} a →
      IsLeast {m : ℕ | IsWitness k m} b → a < b

def H2 : Prop :=
  ∀ n k : ℕ, 75 < n → n ≤ 150 → 18 < n → n < k →
    ∀ a b : ℕ, IsLeast {m : ℕ | IsWitness n m} a →
      IsLeast {m : ℕ | IsWitness k m} b → a < b

theorem main : H1 → H2 → OMA.R_oeis_a396018_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n k hhi
  by_cases h : n ≤ 75
  · exact h1 n k h
  · exact h2 n k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a396018_R1_H2_R1_H1_R1_H1_R1
