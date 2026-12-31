import OMAReductions.R_mo_376040_R1_H1_R1_H1_R1

/-!
Refine H2 at a = 300.
-/

namespace OMA.R_mo_376040_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ a b : ℕ, 150 < a → a ≤ 300 → a ≤ 300 → 1 < a → 1 < b → Nat.Coprime a b → Odd a → Odd b →
    ∀ u v N : ℕ, 1 ≤ v → v ≤ u → 1 ≤ N →
      ∃ p : ℕ, Nat.Prime p ∧ ¬ p ∣ a ∧ ¬ p ∣ b ∧
        |(orderOf (a : ZMod p) : ℤ) * (v : ℤ) - (orderOf (b : ZMod p) : ℤ) * (u : ℤ)| * (N : ℤ) <
          (orderOf (b : ZMod p) : ℤ) * (v : ℤ)

def H2 : Prop :=
  ∀ a b : ℕ, 300 < a → a ≤ 300 → 1 < a → 1 < b → Nat.Coprime a b → Odd a → Odd b →
    ∀ u v N : ℕ, 1 ≤ v → v ≤ u → 1 ≤ N →
      ∃ p : ℕ, Nat.Prime p ∧ ¬ p ∣ a ∧ ¬ p ∣ b ∧
        |(orderOf (a : ZMod p) : ℤ) * (v : ℤ) - (orderOf (b : ZMod p) : ℤ) * (u : ℤ)| * (N : ℤ) <
          (orderOf (b : ZMod p) : ℤ) * (v : ℤ)

theorem main : H1 → H2 → OMA.R_mo_376040_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 a b hlo
  by_cases h : a ≤ 300
  · exact h1 a b hlo h
  · exact h2 a b (Nat.lt_of_not_ge h)

end OMA.R_mo_376040_R1_H1_R1_H1_R1_H2_R1
