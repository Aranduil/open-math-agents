import OMAReductions.R_oeis_a023108_R1
import Mathlib

/-!
# Splitting the carry step of the 196 trajectory at 200 iterations

Source: https://oeis.org/A023108

Step `oeis-a023108.R1.H1` asks that whenever a reverse-and-add step on the 196 trajectory does not
add a digit, some pair of mirrored digits sums to at least `10`. For the first `200` iterates this
is a finite kernel computation. It is proved in this file as `H1_holds`. The iterates from `200` on
are the open part `H2`.
-/

namespace OMA.R_oeis_a023108_R1_H1_R1

open OMA.S_oeis_a023108

/-- The first `200` iterates. -/
def H1 : Prop := ∀ k : ℕ, k < 200 →
  let x := T^[k] 196
  let l := Nat.digits 10 x
  T x < 10^l.length → ∃ d ∈ l.zipWith (· + ·) l.reverse, 10 ≤ d

/-- The iterates from `200` on. -/
def H2 : Prop := ∀ k : ℕ, 200 ≤ k →
  let x := T^[k] 196
  let l := Nat.digits 10 x
  T x < 10^l.length → ∃ d ∈ l.zipWith (· + ·) l.reverse, 10 ≤ d

/-- The kernel table of the first `200` iterates. -/
lemma table : ∀ k < 200,
    T (T^[k] 196) < 10 ^ (Nat.digits 10 (T^[k] 196)).length →
      ∃ d ∈ (Nat.digits 10 (T^[k] 196)).zipWith (· + ·) (Nat.digits 10 (T^[k] 196)).reverse,
        10 ≤ d := by
  set_option maxHeartbeats 1000000 in set_option maxRecDepth 100000 in decide +kernel

theorem H1_holds : H1 := fun k hk => table k hk

theorem main : H1 → H2 → OMA.R_oeis_a023108_R1.H1 := by
  intro h1 h2 k
  by_cases hlt : k < 200
  · exact h1 k hlt
  · exact h2 k (by omega)

end OMA.R_oeis_a023108_R1_H1_R1
