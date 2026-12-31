import OMAReductions.R_oeis_a230668_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at m = 1268.
-/

namespace OMA.R_oeis_a230668_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a230668

def H1 : Prop :=
  ∀ m : ℕ, 634 < m → m ≤ 1268 → m % 20 = 5 → Good m → ¬ ∀ i : ℕ, i < 5 → Good (m + 2 * i)

def H2 : Prop :=
  ∀ m : ℕ, 1268 < m → m % 20 = 5 → Good m → ¬ ∀ i : ℕ, i < 5 → Good (m + 2 * i)

theorem main : H1 → H2 → OMA.R_oeis_a230668_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1268
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a230668_R1_H2_R1_H1_R1_H2_R1_H2_R1
