import OMAReductions.R_oeis_a258580_R1_H1_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_oeis_a258580_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a258580 (prime)

def H1 : Prop :=
  ∀ n D : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → 2 ≤ n → 3 ≤ D → ∀ c : ℕ, c = 1 ∨ c = D - 1 →
    ∃ s : ℕ, ∀ t < n, prime (s + t + 1) % D = c

def H2 : Prop :=
  ∀ n D : ℕ, 300 < n → n ≤ 300 → 2 ≤ n → 3 ≤ D → ∀ c : ℕ, c = 1 ∨ c = D - 1 →
    ∃ s : ℕ, ∀ t < n, prime (s + t + 1) % D = c

theorem main : H1 → H2 → OMA.R_oeis_a258580_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n D hlo
  by_cases h : n ≤ 300
  · exact h1 n D hlo h
  · exact h2 n D (Nat.lt_of_not_ge h)

end OMA.R_oeis_a258580_R1_H1_R1_H1_R1_H2_R1
