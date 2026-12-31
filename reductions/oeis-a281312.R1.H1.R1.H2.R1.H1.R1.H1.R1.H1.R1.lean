import OMAReductions.R_oeis_a281312_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
Bisect H1 at t = 75.
-/

namespace OMA.R_oeis_a281312_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ t : ℕ, t ≤ 75 → (t = 67 ∨ t = 84 ∨ t = 390 ∨ t = 784) →
    ¬(t % 3 = 2 ∨ t % 4 = 1 ∨ t % 12 = 10 ∨ t % 10 = 3 ∨ t % 18 = 4 ∨
      t % 28 = 19 ∨ t % 60 = 36 ∨ t % 210 = 148 ∨ t % 1260 = 1180) → (2^t+3).Prime →
    ¬(2*(2^t+3)+1).Prime → ¬((2^2^t+1).Prime ∧ (2^(2^t+3)-1).Prime)

def H2 : Prop :=
  ∀ t : ℕ, 75 < t → t ≤ 150 → (t = 67 ∨ t = 84 ∨ t = 390 ∨ t = 784) →
    ¬(t % 3 = 2 ∨ t % 4 = 1 ∨ t % 12 = 10 ∨ t % 10 = 3 ∨ t % 18 = 4 ∨
      t % 28 = 19 ∨ t % 60 = 36 ∨ t % 210 = 148 ∨ t % 1260 = 1180) → (2^t+3).Prime →
    ¬(2*(2^t+3)+1).Prime → ¬((2^2^t+1).Prime ∧ (2^(2^t+3)-1).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a281312_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 t hhi
  by_cases h : t ≤ 75
  · exact h1 t h
  · exact h2 t (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a281312_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
