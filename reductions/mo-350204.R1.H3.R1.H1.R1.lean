import OMAReductions.R_mo_350204_R1_H3_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_mo_350204_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → Odd k → 9 ≤ k → ∀ q : ℚ, 0 < q →
    ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ q = (a ^ k + b ^ k) / (c ^ k + d ^ k)

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → Odd k → 9 ≤ k → ∀ q : ℚ, 0 < q →
    ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ q = (a ^ k + b ^ k) / (c ^ k + d ^ k)

theorem main : H1 → H2 → OMA.R_mo_350204_R1_H3_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_350204_R1_H3_R1_H1_R1
