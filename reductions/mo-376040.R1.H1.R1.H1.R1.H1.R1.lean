import OMAReductions.R_mo_376040_R1_H1_R1_H1_R1

/-!
Bisect H1 at a = 75.
-/

namespace OMA.R_mo_376040_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ a b : ℕ, a ≤ 75 → 1 < a → 1 < b → Nat.Coprime a b → Odd a → Odd b →
    ∀ u v N : ℕ, 1 ≤ v → v ≤ u → 1 ≤ N →
      ∃ p : ℕ, Nat.Prime p ∧ ¬ p ∣ a ∧ ¬ p ∣ b ∧
        |(orderOf (a : ZMod p) : ℤ) * (v : ℤ) - (orderOf (b : ZMod p) : ℤ) * (u : ℤ)| * (N : ℤ) <
          (orderOf (b : ZMod p) : ℤ) * (v : ℤ)

def H2 : Prop :=
  ∀ a b : ℕ, 75 < a → a ≤ 150 → 1 < a → 1 < b → Nat.Coprime a b → Odd a → Odd b →
    ∀ u v N : ℕ, 1 ≤ v → v ≤ u → 1 ≤ N →
      ∃ p : ℕ, Nat.Prime p ∧ ¬ p ∣ a ∧ ¬ p ∣ b ∧
        |(orderOf (a : ZMod p) : ℤ) * (v : ℤ) - (orderOf (b : ZMod p) : ℤ) * (u : ℤ)| * (N : ℤ) <
          (orderOf (b : ZMod p) : ℤ) * (v : ℤ)

theorem main : H1 → H2 → OMA.R_mo_376040_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 a b hhi
  by_cases h : a ≤ 75
  · exact h1 a b h
  · exact h2 a b (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_376040_R1_H1_R1_H1_R1_H1_R1
