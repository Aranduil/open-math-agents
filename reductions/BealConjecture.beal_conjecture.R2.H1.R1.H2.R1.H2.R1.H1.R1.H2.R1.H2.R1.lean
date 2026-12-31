import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at a = 1200.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a b i j p k : ℕ, 600 < a → a ≤ 1200 → ∀ u v : ℤ,
    0 < a → 0 < b → 2 ≤ i → 2 ≤ j → 2 < k → Odd k →
    Nat.Coprime a b → Even a → Odd b →
    (¬ ∃ s : ℕ, 0 < s ∧ a = 2 ^ s) → (¬ ∃ s : ℕ, 0 < s ∧ b = 2 ^ s) →
    2 < p → p.Prime → p % 8 = 1 → Nat.Coprime i j →
    (∀ s : ℕ, 1 ≤ s → s + 2 ≤ 2 * i → 2 ^ s ∣ 2 * j → Nat.ModEq (2 ^ (s + 2)) p 1) →
    IsCoprime u v → u ^ 2 + v ^ 2 = (p : ℤ) → (4 : ℤ) ∣ u → v % 2 = 1 →
    u ≠ 0 → v ≠ 0 → u ∣ (a : ℤ) ^ i → v ∣ (b : ℤ) ^ j →
    (⟨u, v⟩ : Zsqrtd (-1)) ^ k ≠ ⟨(a : ℤ) ^ i, (b : ℤ) ^ j⟩

def H2 : Prop :=
  ∀ a b i j p k : ℕ, 1200 < a → ∀ u v : ℤ,
    0 < a → 0 < b → 2 ≤ i → 2 ≤ j → 2 < k → Odd k →
    Nat.Coprime a b → Even a → Odd b →
    (¬ ∃ s : ℕ, 0 < s ∧ a = 2 ^ s) → (¬ ∃ s : ℕ, 0 < s ∧ b = 2 ^ s) →
    2 < p → p.Prime → p % 8 = 1 → Nat.Coprime i j →
    (∀ s : ℕ, 1 ≤ s → s + 2 ≤ 2 * i → 2 ^ s ∣ 2 * j → Nat.ModEq (2 ^ (s + 2)) p 1) →
    IsCoprime u v → u ^ 2 + v ^ 2 = (p : ℤ) → (4 : ℤ) ∣ u → v % 2 = 1 →
    u ≠ 0 → v ≠ 0 → u ∣ (a : ℤ) ^ i → v ∣ (b : ℤ) ^ j →
    (⟨u, v⟩ : Zsqrtd (-1)) ^ k ≠ ⟨(a : ℤ) ^ i, (b : ℤ) ^ j⟩

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 a b i j p k hlo
  by_cases h : a ≤ 1200
  · exact h1 a b i j p k hlo h
  · exact h2 a b i j p k (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
