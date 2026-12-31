import OMAReductions.R_oeis_a240823_R1
import Mathlib

/-!
# An exact first-difference identity for the even branch
Credit: @Zihanbubu. Source: https://oeis.org/A240823.
Compare the two successive half-scale recurrences. The second
argument in one row is one step beyond the first in the preceding
row. This yields a one-sided test on jumps sampled at a lag, with
a separate lower envelope. Both estimates remain open.
Use four_even and halfQ_rec from the parent:
https://github.com/lefttosolve2/open-math-agents/pull/150850
Related LTS root notes 2424951 (secants) and 2598900 (comparison of
parents) motivated looking for a different cancellation.
-/

namespace OMA.R_oeis_a240823_R1_H1_R1
open OMA.S_oeis_a240823
open MetaFibonacciLift

/-- In the absence of truncation at the first argument, the change
of excess over the identity is one jump minus a sibling value. -/
def H1 : Prop := ∀ q : ℕ → ℕ,
  (∀ n : ℕ, 2 < n → q n = q (n - q (n-1)) + q (n - q (n-2))) →
  ∀ n : ℕ, 4 ≤ n → q (n-1) ≤ n →
  let a := n - q (n-1)
  let b := n - q (n-2)
  let c := n-1 - q (n-3)
  q n + a + q (b-1) + q c = q a + n + q b

/-- A lower envelope only, with no restriction on positive jumps. -/
def H2 : Prop := ∀ q : ℕ → ℕ, q 0 = 1 → q 1 = 1 → q 2 = 2 →
  (∀ n : ℕ, 2 < n → q n = q (n - q (n-1)) + q (n - q (n-2))) →
  ∀ i, i ≤ 3*q i

/-- A bound on a single jump in terms of the *index* of the other
sibling. There is no lower bound on values here. -/
def H3 : Prop := ∀ q : ℕ → ℕ, q 0 = 1 → q 1 = 1 → q 2 = 2 →
  (∀ n : ℕ, 2 < n → q n = q (n - q (n-1)) + q (n - q (n-2))) →
  ∀ n : ℕ, 4 ≤ n →
  let b := n - q (n-2)
  let c := n-1 - q (n-3)
  3*q b ≤ 3*q (b-1) + c + 2

theorem cancel : H1 := by
  intro q recu n hn small
  have prev := recu (n-1) (by omega)
  rw [show n-1-1 = n-2 by omega,show n-1-2 = n-3 by omega,
      show n-1-q (n-2) = n-q (n-2)-1 by omega] at prev
  have cur := recu n (by omega)
  dsimp only
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a240823_R1.H1 := by
  intro ident floor jump f seed pos eqn
  let q := fun i : ℕ => f (2*i)/2
  have h0 : q 0 = 1 := by unfold q; rw [seed _ (by decide)]; decide
  have h1 : q 1 = 1 := by unfold q; rw [seed _ (by decide)]; decide
  have h2 : q 2 = 2 := by unfold q; rw [seed _ (by decide)]; decide
  have hpos (i : ℕ) : 0 < q i := by
    obtain ⟨v,hv⟩ := four_even f seed pos eqn i
    have := pos (2*i)
    unfold q
    omega
  have recu (n : ℕ) (h : 2 < n) : q n = q (n - q (n-1)) + q (n - q (n-2)) :=
    halfQ_rec f seed pos eqn n h
  have h3 : q 3 = 3 := by
    rw [recu 3 (by decide)]
    change q (3-q 2) + q (3-q 1) = 3
    rw [h2,h1]
    change 1 + q 2 = 3
    rw [h2]
  have bound (n : ℕ) (hn : 0 < n) : q n ≤ n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases sm : n < 4
      · interval_cases n <;> omega
      have l : q (n-1) ≤ n-1 := ih (n-1) (by omega) (by omega)
      have r := ident q recu n (by omega) (by omega)
      have up := jump q h0 h1 h2 recu n (by omega)
      have lo := floor q h0 h1 h2 recu (n-1-q (n-3))
      have := hpos (n-1)
      have old := ih (n-q (n-1)) (by omega) (by omega)
      dsimp only at r up
      omega
  exact fun m hm => bound m (by omega)

end OMA.R_oeis_a240823_R1_H1_R1
