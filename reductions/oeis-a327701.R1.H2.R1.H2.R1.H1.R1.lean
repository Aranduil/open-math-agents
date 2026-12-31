import OMAReductions.R_oeis_a327701_R1_H2_R1_H2_R1

/-!
Bisect H1 band (0, 300] at L = 150.
-/

namespace OMA.R_oeis_a327701_R1_H2_R1_H2_R1_H1_R1

open Finset OMA.S_oeis_a327701

def H1 : Prop :=
  ∀ L : ℕ, 0 < L → L ≤ 150 → ∀ w : List (ZMod L), (∀ u ∈ w, IsUnit u) → w.length ≤ L^2 →
    ∃ a l : ℕ, 3 ≤ a ∧
      (((List.range' a l).filter fun j => decide (j+2).Prime).map
        fun j => (↑(j+2 : ℕ) : ZMod L)) = w

def H2 : Prop :=
  ∀ L : ℕ, 150 < L → L ≤ 300 → ∀ w : List (ZMod L), (∀ u ∈ w, IsUnit u) → w.length ≤ L^2 →
    ∃ a l : ℕ, 3 ≤ a ∧
      (((List.range' a l).filter fun j => decide (j+2).Prime).map
        fun j => (↑(j+2 : ℕ) : ZMod L)) = w

theorem main : H1 → H2 → OMA.R_oeis_a327701_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 L hlo hhi
  by_cases h : L ≤ 150
  · exact h1 L hlo h
  · exact h2 L (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a327701_R1_H2_R1_H2_R1_H1_R1
