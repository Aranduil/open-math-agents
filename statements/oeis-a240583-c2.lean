-- corrects: oeis-a240583
import Mathlib

/-!
OEIS A240583. Absence of later exceptions.
Source: https://oeis.org/A240583
Credit: @saphitv

This asks whether there is no next exception, with adjacency at distance one.
No claim is made about the reported exceptions below the cutoff.
-/

namespace OMA.S_oeis_a240583_c2

/-- Membership in A240583, using both nonsquare tests in the OEIS program. -/
def IsTerm (p : ℕ) : Prop :=
  let q := p / 2
  p.Prime ∧ p = 2 * q + 1 ∧ q % 4 = 3 ∧ Squarefree q ∧
    ¬ IsSquare (4 * p - q) ∧ ¬ IsSquare (q + 1)

/-- One sequence term lies at distance at most E and is either adjacent or at prime distance. -/
def Covered (E : ℕ) : Prop :=
  ∃ p ∈ Finset.range (2 * E + 1), IsTerm p ∧ Nat.dist E p ≤ E ∧
    (Nat.dist E p = 1 ∨ (Nat.dist E p).Prime)

def Exceptional (E : ℕ) : Prop := 47 < E ∧ Even E ∧ ¬ Covered E

def laterExceptions : Set ℕ := {E | 1488694 < E ∧ Exceptional E}

/-- The first exception beyond the reported cutoff, or infinity if the set is empty. -/
noncomputable def nextException : WithTop ℕ :=
  sInf ((fun E : ℕ => (E : WithTop ℕ)) '' laterExceptions)

/-- The denominator N counts the even integers 0, 2, ..., 2(N-1). -/
noncomputable def exceptionCount (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter (fun j => Exceptional (2 * j))).card

theorem main :
    laterExceptions = ∅ := by
  sorry

end OMA.S_oeis_a240583_c2
