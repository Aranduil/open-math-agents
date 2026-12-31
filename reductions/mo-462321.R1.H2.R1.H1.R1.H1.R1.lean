import OMAReductions.R_mo_462321_R1_H2_R1_H1_R1

/-!
Bisect H1 at i = 75.
-/

namespace OMA.R_mo_462321_R1_H2_R1_H1_R1_H1_R1

open OMA.S_mo_462321

def H1 : Prop :=
  ∀ i j : ℕ, i ≤ 75 → i < j → f^[i] 7 ≠ f^[j] 7

def H2 : Prop :=
  ∀ i j : ℕ, 75 < i → i ≤ 150 → i < j → f^[i] 7 ≠ f^[j] 7

theorem main : H1 → H2 → OMA.R_mo_462321_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 i j hhi
  by_cases h : i ≤ 75
  · exact h1 i j h
  · exact h2 i j (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_462321_R1_H2_R1_H1_R1_H1_R1
