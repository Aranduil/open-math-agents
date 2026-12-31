import OMAReductions.R_arxiv_2608_17771_R1

/-!
For r independent polynomials in the space of degree at most d,
let N be that space's dimension. When N-r ≤ d, interpolation at
N-r+1 common zeros would give that many independent evaluation
functionals annihilating the span, contradicting its codimension.
The predicted maximum is at least N-r, since the mixed-radix
values of the smaller exponent vectors are distinct nonnegative integers.
-/

namespace OMA.R_arxiv_2608_17771_R1_H4_R1

open OMA.S_arxiv_2608_17771

/-- The upper bound when the number of equations is within d of full rank. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (d m k r : ℕ),
    2 ≤ d → k + 1 < m → m - k < r → r ≤ Nat.choose (m + d) d →
    d + 1 ≤ Fintype.card K → Nat.choose (m+d) d ≤ r+d →
    ∀ f : Fin r → MvPolynomial (Fin m) K,
      IsAdmissible d k f → rationalPointCount f ≤ predictedMaximum d m k r (Fintype.card K)

/-- The upper bound for the remaining equation counts. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (d m k r : ℕ),
    2 ≤ d → k + 1 < m → m - k < r → r ≤ Nat.choose (m + d) d →
    d + 1 ≤ Fintype.card K → r+d < Nat.choose (m+d) d →
    ∀ f : Fin r → MvPolynomial (Fin m) K,
      IsAdmissible d k f → rationalPointCount f ≤ predictedMaximum d m k r (Fintype.card K)

theorem main : H1 → H2 → OMA.R_arxiv_2608_17771_R1.H4 := by
  intro high low K _ _ d m k r hd hkm hkr hr hq
  rcases le_or_gt (Nat.choose (m+d) d) (r+d) with h | h
  · exact high K d m k r hd hkm hkr hr hq h
  · exact low K d m k r hd hkm hkr hr hq h

end OMA.R_arxiv_2608_17771_R1_H4_R1
