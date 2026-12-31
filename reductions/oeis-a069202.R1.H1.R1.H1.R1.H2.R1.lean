import OMAReductions.R_oeis_a069202_R1_H1_R1_H1_R1

/-!
Refine H2 at x = 300.
-/

namespace OMA.R_oeis_a069202_R1_H1_R1_H1_R1_H2_R1

open Filter Topology Real OMA.S_oeis_a069202

def H1 : Prop :=
  ∀ x y : ℕ, 150 < x → x ≤ 300 → x ≤ 300 → 0 < x → 0 < y → x ≠ y → Odd x → Odd y →
    Tendsto (fun n : ℕ => Real.log (s x y n) / n) atTop (𝓝 (1 / 4))

def H2 : Prop :=
  ∀ x y : ℕ, 300 < x → x ≤ 300 → 0 < x → 0 < y → x ≠ y → Odd x → Odd y →
    Tendsto (fun n : ℕ => Real.log (s x y n) / n) atTop (𝓝 (1 / 4))

theorem main : H1 → H2 → OMA.R_oeis_a069202_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 x y hlo
  by_cases h : x ≤ 300
  · exact h1 x y hlo h
  · exact h2 x y (Nat.lt_of_not_ge h)

end OMA.R_oeis_a069202_R1_H1_R1_H1_R1_H2_R1
