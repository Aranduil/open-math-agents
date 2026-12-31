import OMAReductions.R_oeis_a343020_R1_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_oeis_a343020_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n p : ℕ, n ≤ 150 → 7 ≤ n → n % 2 = 1 →
    IsLeast {q : ℕ | q.Prime ∧ OMA.S_oeis_a343020.tau (q + 1) = 2 ^ n} p →
    ∀ m : ℕ, 4 ≤ m → ¬ m.Prime → 4 ≤ OMA.S_oeis_a343020.tau m →
      2 ^ (4 * n - 2) ≤ m + 1 →
      OMA.S_oeis_a343020.tau (m + 1) = OMA.S_oeis_a343020.tau m ^ n → p ≤ m

def H2 : Prop :=
  ∀ n p : ℕ, 150 < n → n ≤ 300 → 7 ≤ n → n % 2 = 1 →
    IsLeast {q : ℕ | q.Prime ∧ OMA.S_oeis_a343020.tau (q + 1) = 2 ^ n} p →
    ∀ m : ℕ, 4 ≤ m → ¬ m.Prime → 4 ≤ OMA.S_oeis_a343020.tau m →
      2 ^ (4 * n - 2) ≤ m + 1 →
      OMA.S_oeis_a343020.tau (m + 1) = OMA.S_oeis_a343020.tau m ^ n → p ≤ m

theorem main : H1 → H2 → OMA.R_oeis_a343020_R1_H1_R1.H1 := by
  intro h1 h2 n p hhi
  by_cases h : n ≤ 150
  · exact h1 n p h
  · exact h2 n p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a343020_R1_H1_R1_H1_R1
