import OMAReductions.R_mo_211283_R1_H1_R1_H2_R1

/-!
Bisect H1 at b = 150.
-/

namespace OMA.R_mo_211283_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ b : ℕ, b ≤ 150 → (∃ a : ℕ, 3 ≤ a ∧ b = a ^ 12) → b % 90 = 55 →
    Set.Infinite {k : ℕ | (Nat.digits 10 (b ^ (k + 1))).«sum» < (Nat.digits 10 (b ^ k)).«sum»}

def H2 : Prop :=
  ∀ b : ℕ, 150 < b → b ≤ 300 → (∃ a : ℕ, 3 ≤ a ∧ b = a ^ 12) → b % 90 = 55 →
    Set.Infinite {k : ℕ | (Nat.digits 10 (b ^ (k + 1))).«sum» < (Nat.digits 10 (b ^ k)).«sum»}

theorem main : H1 → H2 → OMA.R_mo_211283_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 b hhi
  by_cases h : b ≤ 150
  · exact h1 b h
  · exact h2 b (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_211283_R1_H1_R1_H2_R1_H1_R1
