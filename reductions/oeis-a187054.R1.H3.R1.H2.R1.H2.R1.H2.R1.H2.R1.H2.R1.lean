import OMAReductions.R_oeis_a187054_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 5055724.
-/

namespace OMA.R_oeis_a187054_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 2527862 < n → n ≤ 5055724 → Squarefree n → n%8 = 7 → ¬ 5 ∣ n →
    ∃ z : ℕ, Odd z ∧ 125*z^2 < n ∧
      ∀ p : ℕ, p.Prime → p%4 = 3 → p*p < (n-125*z^2)/2 → Even (padicValNat p ((n-125*z^2)/2))

def H2 : Prop :=
  ∀ n : ℕ, 5055724 < n → Squarefree n → n%8 = 7 → ¬ 5 ∣ n →
    ∃ z : ℕ, Odd z ∧ 125*z^2 < n ∧
      ∀ p : ℕ, p.Prime → p%4 = 3 → p*p < (n-125*z^2)/2 → Even (padicValNat p ((n-125*z^2)/2))

theorem main : H1 → H2 → OMA.R_oeis_a187054_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 5055724
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a187054_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
