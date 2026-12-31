import OMAReductions.R_mo_390539_R1_H2_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_mo_390539_R1_H2_R1_H1_R1

open OMA.S_mo_390539

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → 2 < k → ∀ f : (Fin k → ℕ) → ℤ,
    ∃ N v : ℕ, 0 < N ∧ k ∣ N ∧ v < N ∧ ∃ r : ℤ,
      ∀ a : Fin k → ℕ, StrictMono a → (∀ i, a i < N) → v ∈ Set.range a →
        f a % (M k N : ℤ) ≠ r % (M k N : ℤ)

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → 2 < k → ∀ f : (Fin k → ℕ) → ℤ,
    ∃ N v : ℕ, 0 < N ∧ k ∣ N ∧ v < N ∧ ∃ r : ℤ,
      ∀ a : Fin k → ℕ, StrictMono a → (∀ i, a i < N) → v ∈ Set.range a →
        f a % (M k N : ℤ) ≠ r % (M k N : ℤ)

theorem main : H1 → H2 → OMA.R_mo_390539_R1_H2_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_390539_R1_H2_R1_H1_R1
