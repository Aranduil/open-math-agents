import OMAReductions.R_oeis_a072296_R1_H1_R2

/-!
Split H1 at m = 300.
-/

namespace OMA.R_oeis_a072296_R1_H1_R2_H1_R1

open Finset

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → Even m → 10 ≤ m →
    ∃ z : ℕ, (z-1)^5 ≤ m^2 ∧ m^2 < z^5 ∧ m < z^3 ∧
      ((Icc 2 (m-2)).filter fun p => z < p.minFac ∧ z < (m-p).minFac).Nonempty

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → Even m → 10 ≤ m →
    ∃ z : ℕ, (z-1)^5 ≤ m^2 ∧ m^2 < z^5 ∧ m < z^3 ∧
      ((Icc 2 (m-2)).filter fun p => z < p.minFac ∧ z < (m-p).minFac).Nonempty

theorem main : H1 → H2 → OMA.R_oeis_a072296_R1_H1_R2.H1 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_oeis_a072296_R1_H1_R2_H1_R1
