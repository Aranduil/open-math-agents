import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at a = 75.
-/

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ a m : ℕ, a ≤ 75 → 0 < a → 1 < m → Odd m → OeisA249609.isEvil m = false →
    256 ≤ 2^a*m → m ≤ 2^a →
    ((Nat.digits 2 (m*m-1)).count 1 + a) % 2 ≠ (Nat.digits 2 (m-1)).count 1 % 2 →
    ∃ k ∈ List.range' 1 (2^a*m), OeisA249609.isEvil ((2^a*m).choose k) = true

def H2 : Prop :=
  ∀ a m : ℕ, 75 < a → a ≤ 150 → 0 < a → 1 < m → Odd m → OeisA249609.isEvil m = false →
    256 ≤ 2^a*m → m ≤ 2^a →
    ((Nat.digits 2 (m*m-1)).count 1 + a) % 2 ≠ (Nat.digits 2 (m-1)).count 1 % 2 →
    ∃ k ∈ List.range' 1 (2^a*m), OeisA249609.isEvil ((2^a*m).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 a m hhi
  by_cases h : a ≤ 75
  · exact h1 a m h
  · exact h2 a m (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
