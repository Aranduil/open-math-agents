import OMAReductions.R_oeis_a036840_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a036840_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a036840 Finset

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → ∀ P : ℕ, ∃ C : ℕ, ∀ i d : ℕ, d ∣ T n (2*i+1) →
    (∀ p : ℕ, p.Prime → p ∣ d → p ≤ P) → d ≤ C

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → ∀ P : ℕ, ∃ C : ℕ, ∀ i d : ℕ, d ∣ T n (2*i+1) →
    (∀ p : ℕ, p.Prime → p ∣ d → p ≤ P) → d ≤ C

theorem main : H1 → H2 → OMA.R_oeis_a036840_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a036840_R1_H2_R1_H2_R1_H2_R1
