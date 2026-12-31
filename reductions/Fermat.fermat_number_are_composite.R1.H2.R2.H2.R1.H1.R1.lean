import OMAReductions.R_Fermat_fermat_number_are_composite_R1_H2_R2_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_Fermat_fermat_number_are_composite_R1_H2_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → (n = 20 ∨ n = 24) →
    (3 : ZMod n.fermatNumber) ^ ((n.fermatNumber - 1) / 2) ≠ -1

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → (n = 20 ∨ n = 24) →
    (3 : ZMod n.fermatNumber) ^ ((n.fermatNumber - 1) / 2) ≠ -1

theorem main : H1 → H2 → OMA.R_Fermat_fermat_number_are_composite_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_Fermat_fermat_number_are_composite_R1_H2_R2_H2_R1_H1_R1
