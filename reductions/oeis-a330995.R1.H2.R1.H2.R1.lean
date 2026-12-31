import OMAReductions.R_oeis_a330995_R1_H2_R1

/-!
Refine H2 at r = 11.
-/

namespace OMA.R_oeis_a330995_R1_H2_R1_H2_R1

open Finset Nat.Partition PowerSeries
open scoped PowerSeries.WithPiTopology
open OMA.S_oeis_a330995 (P Q a)

def H1 : Prop :=
  ∀ r : ℕ, 1 < r → r ≤ 11 → ∀ n : ℕ, 128 ≤ n →
  (∀ p : ℕ, p.Prime → p ∣ r → n^2 < p) →
  2^(2*n.sqrt-4) < n^2*r → r ≤ 2^(3*(n.sqrt+1)) →
  let E := PowerSeries.pentagonalSeries (ZMod r)
  let T := E^(r-1)
  coeff n T ≠ 0 ∨ coeff n (T * PowerSeries.expand 2 (by decide) E) ≠ 0

open OMA.S_oeis_a330995 (P Q a)

def H2 : Prop :=
  ∀ r : ℕ, 11 < r → ∀ n : ℕ, 128 ≤ n →
  (∀ p : ℕ, p.Prime → p ∣ r → n^2 < p) →
  2^(2*n.sqrt-4) < n^2*r → r ≤ 2^(3*(n.sqrt+1)) →
  let E := PowerSeries.pentagonalSeries (ZMod r)
  let T := E^(r-1)
  coeff n T ≠ 0 ∨ coeff n (T * PowerSeries.expand 2 (by decide) E) ≠ 0

open OMA.S_oeis_a330995 (P Q a)

theorem main : H1 → H2 → OMA.R_oeis_a330995_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 11
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a330995_R1_H2_R1_H2_R1
