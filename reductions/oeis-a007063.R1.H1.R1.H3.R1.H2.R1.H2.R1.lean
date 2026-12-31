import OMAReductions.R_oeis_a007063_R1_H1_R1_H3_R1_H2_R1

/-!
Refine H2 at i = 92.
-/

namespace OMA.R_oeis_a007063_R1_H1_R1_H3_R1_H2_R1_H2_R1

open OMA.R_oeis_a007063_R1_H1_R1

def H1 : Prop :=
  ∀ i : ℕ, 46 < i → i ≤ 92 → Odd i → ∀ f : ℕ → ℕ, f 0 = 2 * i - 3 →
    f 3 = 2 * i - 39 →
    (∀ t, f (t + 1) =
      if f t = 0 ∨ f t = i + t then 0
      else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1) →
    ∃ t, f t = i + t

def H2 : Prop :=
  ∀ i : ℕ, 92 < i → Odd i → ∀ f : ℕ → ℕ, f 0 = 2 * i - 3 →
    f 3 = 2 * i - 39 →
    (∀ t, f (t + 1) =
      if f t = 0 ∨ f t = i + t then 0
      else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1) →
    ∃ t, f t = i + t

theorem main : H1 → H2 → OMA.R_oeis_a007063_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 i hlo
  by_cases h : i ≤ 92
  · exact h1 i hlo h
  · exact h2 i (Nat.lt_of_not_ge h)

end OMA.R_oeis_a007063_R1_H1_R1_H3_R1_H2_R1_H2_R1
