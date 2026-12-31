import OMAReductions.R_oeis_a386928_R1_H2_R1_H1_R1

/-!
Bisect H1 band [29, 329] at n = 179.
-/

namespace OMA.R_oeis_a386928_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a386928

def H1 : Prop :=
  ∀ n : ℕ, 29 ≤ n → n ≤ 179 → n ≤ 58 → vals.getD (n - 29) 0 = 1 →
    Module.rank ℤ (E n).toAffine.Point ≤ 1

def H2 : Prop :=
  ∀ n : ℕ, 179 < n → n ≤ 329 → n ≤ 58 → vals.getD (n - 29) 0 = 1 →
    Module.rank ℤ (E n).toAffine.Point ≤ 1

theorem main : H1 → H2 → OMA.R_oeis_a386928_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 179
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a386928_R1_H2_R1_H1_R1_H1_R1
