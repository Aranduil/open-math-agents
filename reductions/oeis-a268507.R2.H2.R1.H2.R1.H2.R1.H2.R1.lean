import OMAReductions.R_oeis_a268507_R2_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 4460.
-/

namespace OMA.R_oeis_a268507_R2_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 2230 < n → n ≤ 4460 → Squarefree n → n % 24 = 23 →
    ∃ c : ℕ, c ^ 2 ≤ 3*n ∧ 12*n ≤ 5*c^2 ∧
      ∀ q ∈ (3*n-c^2).primeFactors, q % 4 = 3 →
        Even (padicValNat q (3*n-c^2))

def H2 : Prop :=
  ∀ n : ℕ, 4460 < n → Squarefree n → n % 24 = 23 →
    ∃ c : ℕ, c ^ 2 ≤ 3*n ∧ 12*n ≤ 5*c^2 ∧
      ∀ q ∈ (3*n-c^2).primeFactors, q % 4 = 3 →
        Even (padicValNat q (3*n-c^2))

theorem main : H1 → H2 → OMA.R_oeis_a268507_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 4460
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a268507_R2_H2_R1_H2_R1_H2_R1_H2_R1
