import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H1_R2_H1_R1_H1_R1

/-!
Bisect H1 at a = 75.
-/

namespace OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ a b : ℕ, a ≤ 75 → 0 < a → 0 < b → a.Coprime b →
    3 ^ (2 ^ ((2 ^ ((2 ^ 192000 : ℕ) ^ 50) : ℕ) ^ 3) : ℕ) ≤ a+b →
    a+b ≤ ((a*b*(a+b)).primeFactors.prod id)^2

def H2 : Prop :=
  ∀ a b : ℕ, 75 < a → a ≤ 150 → 0 < a → 0 < b → a.Coprime b →
    3 ^ (2 ^ ((2 ^ ((2 ^ 192000 : ℕ) ^ 50) : ℕ) ^ 3) : ℕ) ≤ a+b →
    a+b ≤ ((a*b*(a+b)).primeFactors.prod id)^2

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 a b hhi
  by_cases h : a ≤ 75
  · exact h1 a b h
  · exact h2 a b (Nat.lt_of_not_ge h) hhi

end OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
