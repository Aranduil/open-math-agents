import OMAReductions.R_oeis_a258580_R1_H1_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_oeis_a258580_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a258580 (prime)

def H1 : Prop :=
  ∀ n D : ℕ, n ≤ 75 → 2 ≤ n → 3 ≤ D → ∀ c : ℕ, c = 1 ∨ c = D - 1 →
    ∃ s : ℕ, ∀ t < n, prime (s + t + 1) % D = c

def H2 : Prop :=
  ∀ n D : ℕ, 75 < n → n ≤ 150 → 2 ≤ n → 3 ≤ D → ∀ c : ℕ, c = 1 ∨ c = D - 1 →
    ∃ s : ℕ, ∀ t < n, prime (s + t + 1) % D = c

theorem main : H1 → H2 → OMA.R_oeis_a258580_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n D hhi
  by_cases h : n ≤ 75
  · exact h1 n D h
  · exact h2 n D (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a258580_R1_H1_R1_H1_R1_H1_R1
