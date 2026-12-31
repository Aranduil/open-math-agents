import OMAReductions.R_oeis_a073330_R2_H1_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a073330_R2_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a073330 Filter Asymptotics
open scoped Topology

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → Odd n → ∃ r : ℕ, Even ((fun x : ℕ => ⌊Real.pi * (x : ℝ)⌋₊)^[r] n)

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → Odd n → ∃ r : ℕ, Even ((fun x : ℕ => ⌊Real.pi * (x : ℝ)⌋₊)^[r] n)

theorem main : H1 → H2 → OMA.R_oeis_a073330_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a073330_R2_H1_R1_H2_R1_H2_R1
