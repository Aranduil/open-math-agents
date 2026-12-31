import OMAReductions.R_oeis_a000959_R2_H1_R1_H2_R1

/-!
Bisect H1 at t = 150.
-/

namespace OMA.R_oeis_a000959_R2_H1_R1_H2_R1_H1_R1

open Finset OMA.S_oeis_a000959

def H1 : Prop :=
  ∀ t i : ℕ, t ≤ 150 → 1 ≤ t → 1 ≤ i → 240 ≤ t + i →
    5 * (lucky (t + i)).sqrt + 20 < i →
    ∀ r : ℕ, r < t →
      lucky (i + 2 + r) - lucky (i + 1 + r) ≤
        2 + 2 * ((Finset.range i).filter (fun j =>
          (∑ s ∈ Finset.range (t + 2 + j),
            ((t + 1 + j).choose s : ZMod 2) *
              (((b 2 (i - j + s) - 1) / 2 : ℤ) : ZMod 2)) ≠ 0)).card

def H2 : Prop :=
  ∀ t i : ℕ, 150 < t → t ≤ 300 → 1 ≤ t → 1 ≤ i → 240 ≤ t + i →
    5 * (lucky (t + i)).sqrt + 20 < i →
    ∀ r : ℕ, r < t →
      lucky (i + 2 + r) - lucky (i + 1 + r) ≤
        2 + 2 * ((Finset.range i).filter (fun j =>
          (∑ s ∈ Finset.range (t + 2 + j),
            ((t + 1 + j).choose s : ZMod 2) *
              (((b 2 (i - j + s) - 1) / 2 : ℤ) : ZMod 2)) ≠ 0)).card

theorem main : H1 → H2 → OMA.R_oeis_a000959_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 t i hhi
  by_cases h : t ≤ 150
  · exact h1 t i h
  · exact h2 t i (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a000959_R2_H1_R1_H2_R1_H1_R1
