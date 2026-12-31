import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Bits
import Mathlib.Topology.Path

/-!
# Polynomial-time computation of planar treewidth

Source: https://hexagonmath.org/2612.00702v1 (Tom C. van der Zanden)
Original question: H. L. Bodlaender, §4.6, https://doi.org/10.4230/DagRep.6.5.94
Encoding and machine conventions: Koucký and Rozhoň, TCS500, TCS-0771,
https://vaclavrozhon.github.io/TCS500/ and https://lefttosolve.com/p/b2-tcs-0771/
Related formal statement: TCS500.Full.D.planarTreewidth in Atlas500/GroupD/GraphTargets.lean
Credit: @HenryHe520

The machine receives only the graph encoding. Its polynomial clock applies to
all bitstrings, while its output is prescribed only on encodings of planar graphs.
-/

namespace OMA.S_b2_tcs_0771

variable {n m : ℕ}

/-- Each undirected edge has one representative, with the smaller label first. -/
abbrev Edge (G : SimpleGraph (Fin n)) :=
  {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2}

/-- The paths have the specified endpoints by their types. Edge interiors
avoid all vertex points, and distinct paths meet only at their endpoints. -/
def IsPlanar (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p : Fin n → ℝ × ℝ, Function.Injective p ∧
    ∃ γ : (e : Edge G) → Path (p e.val.1) (p e.val.2),
      (∀ e, Function.Injective (γ e)) ∧
      (∀ e (s : unitInterval), s ≠ 0 → s ≠ 1 → γ e s ∉ Set.range p) ∧
      ∀ e f, e ≠ f → ∀ s t : unitInterval,
        γ e s = γ f t → (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)

/-- The tree is nonempty by connectedness. Empty bags are allowed. -/
def IsTreeDecomposition (G : SimpleGraph (Fin n)) (T : SimpleGraph (Fin m))
    (bag : Fin m → Finset (Fin n)) : Prop :=
  T.IsTree ∧
  (∀ v, ∃ t, v ∈ bag t) ∧
  (∀ u v, G.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t) ∧
  ∀ v : Fin n, (T.induce {t | v ∈ bag t}).Connected

/-- Subtraction takes place in the integers, giving width −1 for all-empty bags. -/
def width (bag : Fin m → Finset (Fin n)) : ℤ :=
  Int.ofNat (Finset.univ.sup fun t => (bag t).card) - 1

/-- The possible widths range over all finite trees, with no size bound. -/
def widths (G : SimpleGraph (Fin n)) : Set ℤ :=
  {w | ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (bag : Fin m → Finset (Fin n)),
    IsTreeDecomposition G T bag ∧ width bag = w}

/-- Unary vertex count, a zero delimiter, then the strict upper triangle in
lexicographic order. The prefix counts isolated vertices as well. -/
def encode (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List Bool :=
  List.replicate n true ++ [false] ++
    (List.finRange n).flatMap fun i =>
      ((List.finRange n).filter fun j => decide (i < j)).map fun j => decide (G.Adj i j)

/-- Sign followed by the magnitude, most significant bit first. Zero is 00. -/
def signedBinary (z : ℤ) : List Bool :=
  decide (z < 0) :: (if z = 0 then [false] else z.natAbs.bits.reverse)

open Turing

/-- A tape symbol is either blank (none) or a letter. An absent direction
leaves the head in place. -/
def shift {α : Type} (t : Tape (Option α)) (d : Option Dir) : Tape (Option α) :=
  match d with
  | none => t
  | some dir => t.move dir

def displacement : Option Dir → ℤ
  | none => 0
  | some .left => -1
  | some .right => 1

/-- One simultaneous transition. There is no input write instruction.
An absent next state denotes halting after this transition. -/
structure Action (states letters tapes : ℕ) where
  nextState : Option (Fin states)
  inputMove : Option Dir
  workWrite : Fin tapes → Option (Fin letters)
  workMove : Fin tapes → Option Dir
  outputWrite : Option Bool
  outputMove : Option Dir

/-- A single finite table indexed by the control state and scanned symbols. -/
structure Machine where
  states : ℕ
  letters : ℕ
  tapes : ℕ
  start : Fin states
  table : Fin states → Option Bool → (Fin tapes → Option (Fin letters)) →
    Option Bool → Action states letters tapes

/-- The output head position tracks the initial origin for reading the final
word. It is never passed to the transition table. -/
structure Config (M : Machine) where
  state : Option (Fin M.states)
  input : Tape (Option Bool)
  work : Fin M.tapes → Tape (Option (Fin M.letters))
  output : Tape (Option Bool)
  outputPos : ℤ

def bitTape (x : List Bool) : Tape (Option Bool) :=
  Tape.mk₁ (x.map some)

def Machine.initial (M : Machine) (x : List Bool) : Config M where
  state := some M.start
  input := bitTape x
  work := fun _ => Tape.mk₁ []
  output := bitTape []
  outputPos := 0

/-- Each active step reads the old heads, writes the scanned cells and
moves each head by at most one. A halted configuration stays fixed. -/
def Machine.step (M : Machine) (c : Config M) : Config M :=
  match c.state with
  | none => c
  | some q =>
    let a := M.table q c.input.head (fun i => (c.work i).head) c.output.head
    { state := a.nextState
      input := shift c.input a.inputMove
      work := fun i => shift ((c.work i).write (a.workWrite i)) (a.workMove i)
      output := shift (c.output.write a.outputWrite) a.outputMove
      outputPos := c.outputPos + displacement a.outputMove }

def Machine.atClock (M : Machine) (C k : ℕ) (x : List Bool) : Config M :=
  (M.step)^[C * (x.length + 1) ^ k] (M.initial x)

/-- The word begins at the original output cell and all other cells are
blank. The final position of the output head is unrestricted. -/
def Writes {M : Machine} (c : Config M) (y : List Bool) : Prop :=
  ∀ i : ℤ, c.output.nth i = (bitTape y).nth (c.outputPos + i)

open scoped Classical

theorem main :
    ∃ (M : Machine) (C k : ℕ), 1 ≤ C ∧ 1 ≤ k ∧
      (∀ x : List Bool, (M.atClock C k x).state = none) ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsPlanar G →
        ∃ w : ℤ, IsLeast (widths G) w ∧
          Writes (M.atClock C k (encode G)) (signedBinary w) := by
  sorry

end OMA.S_b2_tcs_0771
