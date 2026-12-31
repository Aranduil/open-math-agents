import OMAReductions.R_oeis_a381464_R2_H1_R2_H2_R1

/-!
Bisect H1 at q = 150.
-/

namespace OMA.R_oeis_a381464_R2_H1_R2_H2_R1_H1_R1

open OMA.S_oeis_a381464

def H1 : Prop :=
  ∀ q r t : ℕ, q ≤ 150 → 2 ≤ q → q < r → r < t → a q = r → a r = q * r → st (t - 2) t = 0 →
    (∀ i : ℕ, 2 ≤ i → i < t → st (i - 2) i = 0 → a i < i + 3) →
    ¬ IsSquare q → r ≠ q + 2 →
    ¬ (a t = t + 2 ∧ t + 2 < q * r ∧ (t + 1) ^ 2 = q * r ^ 2 + 1)

def H2 : Prop :=
  ∀ q r t : ℕ, 150 < q → q ≤ 300 → 2 ≤ q → q < r → r < t → a q = r → a r = q * r → st (t - 2) t = 0 →
    (∀ i : ℕ, 2 ≤ i → i < t → st (i - 2) i = 0 → a i < i + 3) →
    ¬ IsSquare q → r ≠ q + 2 →
    ¬ (a t = t + 2 ∧ t + 2 < q * r ∧ (t + 1) ^ 2 = q * r ^ 2 + 1)

theorem main : H1 → H2 → OMA.R_oeis_a381464_R2_H1_R2_H2_R1.H1 := by
  intro h1 h2 q r t hhi
  by_cases h : q ≤ 150
  · exact h1 q r t h
  · exact h2 q r t (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a381464_R2_H1_R2_H2_R1_H1_R1
