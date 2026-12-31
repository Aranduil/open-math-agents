import OMAReductions.R_oeis_a305440_R1_H1_R1_H1_R1

/-!
Bisect H1 band (3957, 268438423] at n = 134221190.
-/

namespace OMA.R_oeis_a305440_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a305440 Polynomial Finset

def H1 : Prop :=
  ∀ n : ℕ, 3957 < n → n ≤ 134221190 → n ≤ 1073741824 →
    (∏ j ∈ Icc 1 46340,(1-(X:(ZMod 4294967296)[X])^(j*(j+1)/2))).coeff n ≠ 0 ∨
    (∏ j ∈ Icc 1 46340,(1-(X:(ZMod 4294967291)[X])^(j*(j+1)/2))).coeff n ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, 134221190 < n → n ≤ 268438423 → n ≤ 1073741824 →
    (∏ j ∈ Icc 1 46340,(1-(X:(ZMod 4294967296)[X])^(j*(j+1)/2))).coeff n ≠ 0 ∨
    (∏ j ∈ Icc 1 46340,(1-(X:(ZMod 4294967291)[X])^(j*(j+1)/2))).coeff n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a305440_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 134221190
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a305440_R1_H1_R1_H1_R1_H1_R1
