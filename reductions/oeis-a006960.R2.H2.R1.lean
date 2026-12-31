import OMAReductions.R_oeis_a006960_R2
import Mathlib

/-!
# Splitting the length-increasing step of the 196 trajectory at 300 iterations

Source: https://oeis.org/A006960

Step `oeis-a006960.R2.H2` asks that whenever a reverse-and-add step on the 196 trajectory adds a
digit, some mirrored digit pair sum differs from both `0` and `11`. For the first `300` iterates this
is a finite kernel computation. It is proved in this file as `H1_holds`. The iterates from `300` on
are the open part `H2`.
-/

namespace OMA.R_oeis_a006960_R2_H2_R1

open OMA.S_oeis_a006960

/-- The first `300` iterates. -/
def H1 : Prop :=
  ∀ k : ℕ, k < 300 →
    let n := revAdd^[k] 196
    let L := (Nat.digits 10 n).length
    10 ^ L ≤ revAdd n →
      ∃ i < L,
        let sum := n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10
        sum ≠ 0 ∧ sum ≠ 11

/-- The iterates from `300` on. -/
def H2 : Prop :=
  ∀ k : ℕ, 300 ≤ k →
    let n := revAdd^[k] 196
    let L := (Nat.digits 10 n).length
    10 ^ L ≤ revAdd n →
      ∃ i < L,
        let sum := n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10
        sum ≠ 0 ∧ sum ≠ 11

/-- The kernel table of the first `300` iterates. -/
lemma table : ∀ k < 300,
    let n := revAdd^[k] 196
    let L := (Nat.digits 10 n).length
    10 ^ L ≤ revAdd n →
      ∃ i < L,
        let sum := n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10
        sum ≠ 0 ∧ sum ≠ 11 := by
  set_option maxHeartbeats 1000000 in set_option maxRecDepth 100000 in decide +kernel

theorem H1_holds : H1 := fun k hk => table k hk

theorem main : H1 → H2 → OMA.R_oeis_a006960_R2.H2 := by
  intro h1 h2 k
  by_cases hlt : k < 300
  · exact h1 k hlt
  · exact h2 k (by omega)

end OMA.R_oeis_a006960_R2_H2_R1
