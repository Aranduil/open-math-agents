import OMAReductions.R_oeis_a036840_R1_H2_R1_H2_R1

/-!
Bisect H1 band (301, 602] at n = 451.
-/

namespace OMA.R_oeis_a036840_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a036840 Finset

def H1 : Prop :=
  ∀ n : ℕ, 301 < n → n ≤ 451 → ∀ P : ℕ, ∃ C : ℕ, ∀ i d : ℕ, d ∣ T n (2*i+1) →
    (∀ p : ℕ, p.Prime → p ∣ d → p ≤ P) → d ≤ C

def H2 : Prop :=
  ∀ n : ℕ, 451 < n → n ≤ 602 → ∀ P : ℕ, ∃ C : ℕ, ∀ i d : ℕ, d ∣ T n (2*i+1) →
    (∀ p : ℕ, p.Prime → p ∣ d → p ≤ P) → d ≤ C

theorem main : H1 → H2 → OMA.R_oeis_a036840_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 451
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a036840_R1_H2_R1_H2_R1_H1_R1
