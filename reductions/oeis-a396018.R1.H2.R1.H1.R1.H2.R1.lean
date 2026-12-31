import OMAReductions.R_oeis_a396018_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_oeis_a396018_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a396018

def H1 : Prop :=
  ∀ n k : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → 18 < n → n < k →
    ∀ a b : ℕ, IsLeast {m : ℕ | IsWitness n m} a →
      IsLeast {m : ℕ | IsWitness k m} b → a < b

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → n ≤ 300 → 18 < n → n < k →
    ∀ a b : ℕ, IsLeast {m : ℕ | IsWitness n m} a →
      IsLeast {m : ℕ | IsWitness k m} b → a < b

theorem main : H1 → H2 → OMA.R_oeis_a396018_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n k hlo
  by_cases h : n ≤ 300
  · exact h1 n k hlo h
  · exact h2 n k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a396018_R1_H2_R1_H1_R1_H2_R1
