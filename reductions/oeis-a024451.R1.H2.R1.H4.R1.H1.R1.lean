import OMAReductions.R_oeis_a024451_R1_H2_R1_H4_R1

/-!
Bisect H1 at r = 150.
-/

namespace OMA.R_oeis_a024451_R1_H2_R1_H4_R1_H1_R1

open OMA.S_oeis_a024451 (a)

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 150 → r.Prime → 1000000 < r →
    r ∣ a (Nat.count Nat.Prime r) → ¬ r ∣ a (Nat.count Nat.Prime r) / r

def H2 : Prop :=
  ∀ r : ℕ, 150 < r → r ≤ 300 → r.Prime → 1000000 < r →
    r ∣ a (Nat.count Nat.Prime r) → ¬ r ∣ a (Nat.count Nat.Prime r) / r

theorem main : H1 → H2 → OMA.R_oeis_a024451_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 r hhi
  by_cases h : r ≤ 150
  · exact h1 r h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a024451_R1_H2_R1_H4_R1_H1_R1
