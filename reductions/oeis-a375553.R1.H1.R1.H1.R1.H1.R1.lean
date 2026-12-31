import OMAReductions.R_oeis_a375553_R1_H1_R1_H1_R1

/-!
Bisect H1 at q = 75.
-/

namespace OMA.R_oeis_a375553_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a375553

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 75 → q.Prime → q ≠ 2 → q ≠ 5 → ∀ M a N : ℕ, 0 < M → a.Coprime M →
    (concat (a + q) q).Coprime M →
    ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ p ≡ a [MOD M] ∧ (concat (p + q) q).Prime

def H2 : Prop :=
  ∀ q : ℕ, 75 < q → q ≤ 150 → q.Prime → q ≠ 2 → q ≠ 5 → ∀ M a N : ℕ, 0 < M → a.Coprime M →
    (concat (a + q) q).Coprime M →
    ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ p ≡ a [MOD M] ∧ (concat (p + q) q).Prime

theorem main : H1 → H2 → OMA.R_oeis_a375553_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 q hhi
  by_cases h : q ≤ 75
  · exact h1 q h
  · exact h2 q (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a375553_R1_H1_R1_H1_R1_H1_R1
