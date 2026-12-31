import OMAReductions.R_oeis_a177356_R2_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_oeis_a177356_R2_H1_R1_H1_R1

open OMA.S_oeis_a177356

def H1 : Prop :=
  ∀ n z : ℕ, n ≤ 150 → 0 < n → n % 2 = 0 → n % 8 ≠ 2 → z < n → z % 2 = 1 →
    (∀ y < n, y % 2 = 0 → rumorSeq 2 n y 4 ≠ rumorSeq 2 n z 4) →
    ∃ m : ℕ, rumorSeq 2 n z m = 0

def H2 : Prop :=
  ∀ n z : ℕ, 150 < n → n ≤ 300 → 0 < n → n % 2 = 0 → n % 8 ≠ 2 → z < n → z % 2 = 1 →
    (∀ y < n, y % 2 = 0 → rumorSeq 2 n y 4 ≠ rumorSeq 2 n z 4) →
    ∃ m : ℕ, rumorSeq 2 n z m = 0

theorem main : H1 → H2 → OMA.R_oeis_a177356_R2_H1_R1.H1 := by
  intro h1 h2 n z hhi
  by_cases h : n ≤ 150
  · exact h1 n z h
  · exact h2 n z (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a177356_R2_H1_R1_H1_R1
