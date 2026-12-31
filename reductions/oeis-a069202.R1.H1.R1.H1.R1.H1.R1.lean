import OMAReductions.R_oeis_a069202_R1_H1_R1_H1_R1

/-!
Bisect H1 at x = 75.
-/

namespace OMA.R_oeis_a069202_R1_H1_R1_H1_R1_H1_R1

open Filter Topology Real OMA.S_oeis_a069202

def H1 : Prop :=
  ∀ x y : ℕ, x ≤ 75 → 0 < x → 0 < y → x ≠ y → Odd x → Odd y →
    Tendsto (fun n : ℕ => Real.log (s x y n) / n) atTop (𝓝 (1 / 4))

def H2 : Prop :=
  ∀ x y : ℕ, 75 < x → x ≤ 150 → 0 < x → 0 < y → x ≠ y → Odd x → Odd y →
    Tendsto (fun n : ℕ => Real.log (s x y n) / n) atTop (𝓝 (1 / 4))

theorem main : H1 → H2 → OMA.R_oeis_a069202_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 x y hhi
  by_cases h : x ≤ 75
  · exact h1 x y h
  · exact h2 x y (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a069202_R1_H1_R1_H1_R1_H1_R1
