import OMAReductions.R_oeis_a321137_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (302, 604] at k = 453.
-/

namespace OMA.R_oeis_a321137_R1_H2_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a321137

def H1 : Prop :=
  ∀ k : ℕ, 302 < k → k ≤ 453 → ∃ B : ℕ, ∀ m : ℕ, 0 < m → Persistence m k →
    (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 13) → m.factorization 11 ≤ B

def H2 : Prop :=
  ∀ k : ℕ, 453 < k → k ≤ 604 → ∃ B : ℕ, ∀ m : ℕ, 0 < m → Persistence m k →
    (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 13) → m.factorization 11 ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a321137_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 453
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a321137_R1_H2_R1_H1_R1_H2_R1_H1_R1
