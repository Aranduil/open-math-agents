-- corrects: mo-283411
import Mathlib

/-!
# If a timed automaton always terminates, there is a run of maximal length

Source: https://mathoverflow.net/questions/283411
Credit: @pankajarm

The question (2017-10-13): "Assume that you have a timed automaton that has an accepting state q_f (that
has no successors) and you know that all the traces of the configuration (q, δ) (for a location q of the
automaton and a clock valuation δ) always terminate, that is they lead to q_f. Does that mean that there
exists a trace of [sic] that has a maximal length (e.g the computation tree of (q, δ) has a finite depth)?" In
the comments the asker points out that König's lemma does not apply directly, since delays are real
numbers and a configuration can have infinitely many successors. The site's problem text counts "a proof
that the lengths are bounded, or a timed automaton and a configuration whose traces all terminate but
have unbounded lengths" as a solution.

Answer stated here: yes, for every timed automaton and every configuration. Termination enters only as
"no run from (q, δ) is infinite", which is implied by the hypothesis of the question; the accepting
location plays no other part.

Conventions. Timed automata are those of Alur and Dill: finitely many locations, clocks and edges; an
edge carries a guard and a set of clocks to reset. Clock constraints are the Boolean combinations of
x ≤ c and x ≥ c with c a natural number (rational constants reduce to this case by a change of the time
unit). Locations may carry invariants, which have to hold during the whole delay and on arrival; the
constraint `top` gives automata without them. One step is a delay t ≥ 0, a real number, followed by one
edge. The length of a run is its number of steps.

Earlier edition. The merged statement mo-283411 (credit @marcusbuffett) does not define timed automata.
It takes an arbitrary transition system and assumes a finite graph that matches its steps in both
directions; the site flagged it for that (review issue 232067 of lefttosolve2/open-math-agents,
CydeWeys, 2026-12-09). Here the automata are defined and the finite graph is constructed in the proof.

Earlier work. The finite graph is the region automaton of Alur and Dill (A theory of timed automata,
Theoret. Comput. Sci. 126 (1994) 183-235). CydeWeys proposed a statement of the question for timed
automata with invariants, with a sketch of the argument through regions, in pull request 157396 of the
repository (2026-11-30, no proof attached). In Lean, Sparsa Roychowdhury proved in the public library
cslib-community/cslib-frontier (pull request 13582, December 2026, file Computability/Automata/Timed/
Region.lean) that clock-region equivalence is a time-abstract bisimulation for timed automata with
invariants and that it has finitely many classes; the library's timed automata files say nothing about
the lengths of runs, and nothing from them is used here.
Follows from: for automata whose guards and invariants are conjunctions of comparisons, which are the ones of
that library, the statement below follows from its theorem configRegionEquiv_isBisimulation and the finite
type RegionState, both by Sparsa Roychowdhury, together with the merged statement mo-283411 of
@marcusbuffett, once a delay and the edge after it are joined into one step and the clock ceilings are
chosen. A negated comparison is again a comparison there, and a guard with "or" reduces to this case by
splitting the edge. Invariants that need an "or" are not covered by that theorem as stated; the same region
method extends to them and is carried out in the proof file. No new method is claimed.
The question itself had no answer on 2026-12-29. Only the Lean proof of the statement below is claimed.
-/

namespace OMA.S_mo_283411_c2

/-- Clock constraints over a set `X` of clocks. -/
inductive Constraint (X : Type*) where
  | top : Constraint X
  | le (x : X) (c : ℕ) : Constraint X
  | ge (x : X) (c : ℕ) : Constraint X
  | not (g : Constraint X) : Constraint X
  | and (g h : Constraint X) : Constraint X

/-- `g.Sat v`: the clock valuation `v` satisfies the constraint `g`. -/
def Constraint.Sat {X : Type*} : Constraint X → (X → NNReal) → Prop
  | .top, _ => True
  | .le x c, v => v x ≤ c
  | .ge x c, v => (c : NNReal) ≤ v x
  | .not g, v => ¬ g.Sat v
  | .and g h, v => g.Sat v ∧ h.Sat v

/-- An edge of a timed automaton: source and target location, guard, and clocks reset to `0`. -/
structure Edge (Q X : Type*) where
  src : Q
  dst : Q
  guard : Constraint X
  reset : Set X

/-- A timed automaton with locations `Q` and clocks `X`. -/
structure TimedAutomaton (Q X : Type*) where
  edges : Set (Edge Q X)
  finite_edges : edges.Finite
  inv : Q → Constraint X

/-- The valuation after the clocks in `r` are set to `0`. -/
noncomputable def resetClocks {X : Type*} (r : Set X) (v : X → NNReal) : X → NNReal :=
  open Classical in fun x => if x ∈ r then 0 else v x

/-- One step between configurations: wait for a time `t ≥ 0` while the invariant of the current location
holds, then take an edge whose guard holds, reset its clocks and arrive with the invariant satisfied. -/
def Step {Q X : Type*} (A : TimedAutomaton Q X) (a b : Q × (X → NNReal)) : Prop :=
  ∃ e ∈ A.edges, e.src = a.1 ∧ e.dst = b.1 ∧ ∃ t : NNReal,
    (∀ u ≤ t, (A.inv a.1).Sat fun x => a.2 x + u) ∧
    (e.guard.Sat fun x => a.2 x + t) ∧
    (b.2 = resetClocks e.reset fun x => a.2 x + t) ∧
    (A.inv b.1).Sat b.2

/-- There is a run with `n` steps from the configuration `a`. -/
def HasRun {Q X : Type*} (A : TimedAutomaton Q X) (a : Q × (X → NNReal)) (n : ℕ) : Prop :=
  ∃ r : ℕ → Q × (X → NNReal), r 0 = a ∧ ∀ i < n, Step A (r i) (r (i + 1))

/-- If no run of a timed automaton from the configuration `a` is infinite, then there is a run from `a`
of maximal length. -/
theorem main : ∀ (Q X : Type*) [Finite Q] [Finite X] (A : TimedAutomaton Q X) (a : Q × (X → NNReal)),
    (¬ ∃ r : ℕ → Q × (X → NNReal), r 0 = a ∧ ∀ i, Step A (r i) (r (i + 1))) →
      ∃ N, HasRun A a N ∧ ∀ n, HasRun A a n → n ≤ N := by
  sorry

end OMA.S_mo_283411_c2
