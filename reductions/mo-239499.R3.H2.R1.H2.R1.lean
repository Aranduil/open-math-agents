import OMAReductions.R_mo_239499_R3_H2_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_mo_239499_R3_H2_R1_H2_R1

open OMA.R_mo_239499_R3

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → m%8 = 5 → ∀ d : ℕ, 38 ≤ d → d%4 = 2 → d ∣ (m-1)/2 →
    ∀ p : ℕ, p.Prime → 262145 < p → p%4 = 1 → d = Nat.gcd ((p-1)/2) ((m-1)/2) →
      p^2 ∣ 2^d+1 → IsSquare (p^2*m-4) →
      ¬ m ∣ 2^((p^2*m-1)/2)+1

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → m%8 = 5 → ∀ d : ℕ, 38 ≤ d → d%4 = 2 → d ∣ (m-1)/2 →
    ∀ p : ℕ, p.Prime → 262145 < p → p%4 = 1 → d = Nat.gcd ((p-1)/2) ((m-1)/2) →
      p^2 ∣ 2^d+1 → IsSquare (p^2*m-4) →
      ¬ m ∣ 2^((p^2*m-1)/2)+1

theorem main : H1 → H2 → OMA.R_mo_239499_R3_H2_R1.H2 := by
  intro h1 h2 m
  by_cases h : m ≤ 300
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_mo_239499_R3_H2_R1_H2_R1
