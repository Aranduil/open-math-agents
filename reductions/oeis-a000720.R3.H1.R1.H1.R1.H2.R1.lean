import OMAReductions.R_oeis_a000720_R3_H1_R1_H1_R1

/-!
Refine H2 at w = 1582.
-/

namespace OMA.R_oeis_a000720_R3_H1_R1_H1_R1_H2_R1

open scoped Nat.Prime

def H1 : Prop :=
  ∀ w : ℕ, 791 < w → w ≤ 1582 → w ≤ 1580 → w ≤ 3158 → w % 2 = 1 → ¬ Nat.Prime w →
    ∀ T : Finset ℕ, T ⊆ Finset.range w → 0 ∈ T → w - 1 ∈ T →
    (∀ q : ℕ, q.Prime → q ≤ w → ∃ r < q, ∀ j ∈ T, (r + j) % q ≠ 0) →
    (∀ a v : ℕ, 2 ≤ v → v < w → a + v ≤ w →
      ((Finset.range v).filter (fun j => a + j ∈ T)).card ≤ π v) →
    T.card ≤ π w

def H2 : Prop :=
  ∀ w : ℕ, 1582 < w → w ≤ 1580 → w ≤ 3158 → w % 2 = 1 → ¬ Nat.Prime w →
    ∀ T : Finset ℕ, T ⊆ Finset.range w → 0 ∈ T → w - 1 ∈ T →
    (∀ q : ℕ, q.Prime → q ≤ w → ∃ r < q, ∀ j ∈ T, (r + j) % q ≠ 0) →
    (∀ a v : ℕ, 2 ≤ v → v < w → a + v ≤ w →
      ((Finset.range v).filter (fun j => a + j ∈ T)).card ≤ π v) →
    T.card ≤ π w

theorem main : H1 → H2 → OMA.R_oeis_a000720_R3_H1_R1_H1_R1.H2 := by
  intro h1 h2 w hlo
  by_cases h : w ≤ 1582
  · exact h1 w hlo h
  · exact h2 w (Nat.lt_of_not_ge h)

end OMA.R_oeis_a000720_R3_H1_R1_H1_R1_H2_R1
