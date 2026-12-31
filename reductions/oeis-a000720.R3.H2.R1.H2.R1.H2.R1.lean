import OMAReductions.R_oeis_a000720_R3_H2_R1_H2_R1

/-!
Refine H2 at w = 16636.
-/

namespace OMA.R_oeis_a000720_R3_H2_R1_H2_R1_H2_R1

open scoped Nat.Prime

def H1 : Prop :=
  ∀ w : ℕ, 8318 < w → w ≤ 16636 → w % 2 = 1 → ¬ Nat.Prime w →
    (∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a + b = w → π w + 1 ≤ π a + π b) →
    ∀ T : Finset ℕ, T ⊆ Finset.range w → 0 ∈ T → w - 1 ∈ T → T.card = π w + 1 →
    (∀ a v : ℕ, 2 ≤ v → v < w → a + v ≤ w →
      ((Finset.range v).filter (fun j => a + j ∈ T)).card ≤ π v) →
    ∀ n : ℕ, w ≤ n → n % 2 = 0 → ∃ j ∈ T, ¬ Nat.Prime (n + 1 + j)

def H2 : Prop :=
  ∀ w : ℕ, 16636 < w → w % 2 = 1 → ¬ Nat.Prime w →
    (∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a + b = w → π w + 1 ≤ π a + π b) →
    ∀ T : Finset ℕ, T ⊆ Finset.range w → 0 ∈ T → w - 1 ∈ T → T.card = π w + 1 →
    (∀ a v : ℕ, 2 ≤ v → v < w → a + v ≤ w →
      ((Finset.range v).filter (fun j => a + j ∈ T)).card ≤ π v) →
    ∀ n : ℕ, w ≤ n → n % 2 = 0 → ∃ j ∈ T, ¬ Nat.Prime (n + 1 + j)

theorem main : H1 → H2 → OMA.R_oeis_a000720_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 w hlo
  by_cases h : w ≤ 16636
  · exact h1 w hlo h
  · exact h2 w (Nat.lt_of_not_ge h)

end OMA.R_oeis_a000720_R3_H2_R1_H2_R1_H2_R1
