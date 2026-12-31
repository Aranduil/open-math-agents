import OMAReductions.R_oeis_a000959_R5_H1_R1_H1_R1_H1_R1

/-!
Bisect H1 at t = 75.
-/

namespace OMA.R_oeis_a000959_R5_H1_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a000959

def H1 : Prop :=
  ∀ t i : ℕ, t ≤ 75 → 1 ≤ t → 1 ≤ i →
    6 ≤ gilbreath (b 2) t (i + 1) →
    (∀ l : ℕ, 1 ≤ l → l ≤ i →
      (∀ j : ℕ, l < j → j ≤ i + 1 → gilbreath (b 2) t j = gilbreath (b 2) t (i + 1)) →
      2 + |gilbreath (b 2) t (i + 1) - gilbreath (b 2) t l| < gilbreath (b 2) t (i + 1)) →
    gilbreath (b 2) t (i + 1) ≤
      2 + ∑ j ∈ Finset.range i, gilbreath (b 2) (t + 1 + j) (i - j)

def H2 : Prop :=
  ∀ t i : ℕ, 75 < t → t ≤ 150 → 1 ≤ t → 1 ≤ i →
    6 ≤ gilbreath (b 2) t (i + 1) →
    (∀ l : ℕ, 1 ≤ l → l ≤ i →
      (∀ j : ℕ, l < j → j ≤ i + 1 → gilbreath (b 2) t j = gilbreath (b 2) t (i + 1)) →
      2 + |gilbreath (b 2) t (i + 1) - gilbreath (b 2) t l| < gilbreath (b 2) t (i + 1)) →
    gilbreath (b 2) t (i + 1) ≤
      2 + ∑ j ∈ Finset.range i, gilbreath (b 2) (t + 1 + j) (i - j)

theorem main : H1 → H2 → OMA.R_oeis_a000959_R5_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 t i hhi
  by_cases h : t ≤ 75
  · exact h1 t i h
  · exact h2 t i (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a000959_R5_H1_R1_H1_R1_H1_R1_H1_R1
