import OMAReductions.R_oeis_a218086_R1_H1_R1

/-!
Refine H1 at k = 8504.
-/

namespace OMA.R_oeis_a218086_R1_H1_R1_H1_R1

open OMA.S_oeis_a218086

def H1 : Prop :=
  ∀ k : ℕ, 4252 < k → k ≤ 8504 → let L := Real.log k
    let v := Real.log L
    let p : ℝ := Nat.nth Nat.Prime (k-1)
    (k : ℝ) * (L + v - 1 + (v - 21/10) / L) ≤ p ∧
      p ≤ (k : ℝ) * (L + v - 1 + (v - 3/2) / L)

def H2 : Prop :=
  ∀ k : ℕ, 8504 < k → let L := Real.log k
    let v := Real.log L
    let p : ℝ := Nat.nth Nat.Prime (k-1)
    (k : ℝ) * (L + v - 1 + (v - 21/10) / L) ≤ p ∧
      p ≤ (k : ℝ) * (L + v - 1 + (v - 3/2) / L)

theorem main : H1 → H2 → OMA.R_oeis_a218086_R1_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 8504
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a218086_R1_H1_R1_H1_R1
