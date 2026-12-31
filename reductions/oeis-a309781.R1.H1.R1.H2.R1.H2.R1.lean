import OMAReductions.R_oeis_a309781_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1212.
-/

namespace OMA.R_oeis_a309781_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 606 < n → n ≤ 1212 → Squarefree (OMA.S_oeis_a309781.a n)

def H2 : Prop :=
  ∀ n : ℕ, 1212 < n → Squarefree (OMA.S_oeis_a309781.a n)

theorem main : H1 → H2 → OMA.R_oeis_a309781_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1212
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a309781_R1_H1_R1_H2_R1_H2_R1
