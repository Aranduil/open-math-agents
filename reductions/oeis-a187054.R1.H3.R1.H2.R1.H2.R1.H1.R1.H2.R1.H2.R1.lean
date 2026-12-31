import OMAReductions.R_oeis_a187054_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1012104.
-/

namespace OMA.R_oeis_a187054_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 506052 < n → n ≤ 1012104 → Squarefree n → n%8 = 3 → ¬ 5 ∣ n →
    ∃ z : ℕ, Odd z ∧ 25*z^2 < n ∧
      ∀ p : ℕ, p.Prime → p%4 = 3 → p*p < (n-25*z^2)/2 → Even (padicValNat p ((n-25*z^2)/2))

def H2 : Prop :=
  ∀ n : ℕ, 1012104 < n → Squarefree n → n%8 = 3 → ¬ 5 ∣ n →
    ∃ z : ℕ, Odd z ∧ 25*z^2 < n ∧
      ∀ p : ℕ, p.Prime → p%4 = 3 → p*p < (n-25*z^2)/2 → Even (padicValNat p ((n-25*z^2)/2))

theorem main : H1 → H2 → OMA.R_oeis_a187054_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1012104
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a187054_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
