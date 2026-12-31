import OMAReductions.R_oeis_a290815_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 1200.
-/

namespace OMA.R_oeis_a290815_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a290815 OMA.R_oeis_a290815_R1
open scoped BigOperators

def H1 : Prop :=
  ∀ m e : ℕ, 600 < m → m ≤ 1200 → 3 ≤ m → 3 ∣ m →
    (9 ∣ m ∨ ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 3 = 1) → 5 ≤ e →
    (m : ℤ)^e ∣ (H 1 m).num → (m : ℤ)^(e-1) ∣ (H 2 m).num

def H2 : Prop :=
  ∀ m e : ℕ, 1200 < m → 3 ≤ m → 3 ∣ m →
    (9 ∣ m ∨ ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 3 = 1) → 5 ≤ e →
    (m : ℤ)^e ∣ (H 1 m).num → (m : ℤ)^(e-1) ∣ (H 2 m).num

theorem main : H1 → H2 → OMA.R_oeis_a290815_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m e hlo
  by_cases h : m ≤ 1200
  · exact h1 m e hlo h
  · exact h2 m e (Nat.lt_of_not_ge h)

end OMA.R_oeis_a290815_R1_H2_R1_H2_R1_H2_R1_H2_R1
