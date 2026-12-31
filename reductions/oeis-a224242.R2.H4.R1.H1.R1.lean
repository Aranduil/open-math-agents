import OMAReductions.R_oeis_a224242_R2_H4_R1

/-!
Bisect H1 at N = 150.
-/

namespace OMA.R_oeis_a224242_R2_H4_R1_H1_R1

open OMA.S_oeis_a224242

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 150 → ∃ k : ℕ, N < k ∧ P k ∧
    ∀ B q : ℕ, (∃ s : ℕ, B = 2^s) → 64 ≤ B → q % 2 = 1 → k = B*q →
      B^3 ≤ k^2 ^^^ (k+1)^2 ∧ B^3 < 8*(k+1)

def H2 : Prop :=
  ∀ N : ℕ, 150 < N → N ≤ 300 → ∃ k : ℕ, N < k ∧ P k ∧
    ∀ B q : ℕ, (∃ s : ℕ, B = 2^s) → 64 ≤ B → q % 2 = 1 → k = B*q →
      B^3 ≤ k^2 ^^^ (k+1)^2 ∧ B^3 < 8*(k+1)

theorem main : H1 → H2 → OMA.R_oeis_a224242_R2_H4_R1.H1 := by
  intro h1 h2 N hhi
  by_cases h : N ≤ 150
  · exact h1 N h
  · exact h2 N (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a224242_R2_H4_R1_H1_R1
