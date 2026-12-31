import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Function.Basic

/-!
# Is the comparator circuit value problem in uniform NC?

Source: https://arxiv.org/abs/1208.2721
Stephen A. Cook, Yuval Filmus and Dai Tri Man Lê, §2.4, Definition 1.
Problem: https://lefttosolve.com/p/e-ccv-nc/
Credit: @HenryHe520

The decision problem asks whether the specified wire outputs one. The
comparator circuit itself is part of the input to the Boolean circuit.
We use logspace uniformity, as in the definition of NC at
https://doi.org/10.1007/s00446-021-00418-2.
-/

namespace OMA.S_e_ccv_nc

variable {n r : ℕ}

def unary (k : ℕ) : List Bool := List.replicate k true ++ [false]

/-- A wire index occupies a fixed number of bits for a given wire count,
most significant bit first. Even the single-wire case uses one bit. -/
def wireBits (i : Fin n) : List Bool :=
  (List.range (Nat.log2 (n - 1) + 1)).reverse.map fun j => i.val.testBit j

structure Instance where
  wires : ℕ
  input : Fin wires → Bool
  gates : List (Fin wires × Fin wires)
  target : Fin wires

/-- Both outputs use the pre-gate values. Ordered pairs may point in either
direction, and the permitted pair (i,i) leaves the wire unchanged. -/
def compareWires (x : Fin n → Bool) (g : Fin n × Fin n) : Fin n → Bool :=
  let i := g.1
  let j := g.2
  Function.update (Function.update x i (x i && x j)) j (x i || x j)

def Instance.value (a : Instance) : Bool :=
  (a.gates.foldl compareWires a.input) a.target

/-- Unary wire count, one bit per wire, unary gate count, ordered pairs of
binary wire indices in execution order, then the designated wire index. -/
def Instance.encode (a : Instance) : List Bool :=
  unary a.wires ++ List.ofFn a.input ++ unary a.gates.length ++
    a.gates.flatMap (fun g => wireBits g.1 ++ wireBits g.2) ++ wireBits a.target

/-- Exactly the yes-instances of CCV. Malformed strings are rejected. -/
def CCV (x : List Bool) : Prop :=
  ∃ a : Instance, a.encode = x ∧ a.value = true

/-! ## Bounded fan-in Boolean circuits with unrestricted fan-out -/

/-- A gate at index r on n input bits may refer only to gates numbered below r. -/
inductive Gate (n r : ℕ) where
  | input (i : Fin n)
  | bit (b : Bool)
  | neg (i : Fin r)
  | and₂ (i j : Fin r)
  | or₂ (i j : Fin r)

structure Circuit (n : ℕ) where
  size : ℕ
  gate : (i : Fin size) → Gate n i.val
  output : Fin size

/-- A gate record consists of a unary tag and its arguments. -/
def Gate.code : Gate n r → List Bool
  | .input i => unary 0 ++ unary i.val
  | .bit b => unary 1 ++ [b]
  | .neg i => unary 2 ++ unary i.val
  | .and₂ i j => unary 3 ++ unary i.val ++ unary j.val
  | .or₂ i j => unary 4 ++ unary i.val ++ unary j.val

def Circuit.description (C : Circuit n) : List Bool :=
  unary n ++ unary C.size ++
    (List.finRange C.size).flatMap (fun i => (C.gate i).code) ++ unary C.output.val

def Gate.eval (x : Fin n → Bool) (prior : List Bool) : Gate n r → Bool
  | .input i => x i
  | .bit b => b
  | .neg i => !(prior.getD i.val false)
  | .and₂ i j => prior.getD i.val false && prior.getD j.val false
  | .or₂ i j => prior.getD i.val false || prior.getD j.val false

def Gate.level (prior : List ℕ) : Gate n r → ℕ
  | .input _ | .bit _ => 0
  | .neg i => prior.getD i.val 0 + 1
  | .and₂ i j | .or₂ i j => max (prior.getD i.val 0) (prior.getD j.val 0) + 1

/-- Evaluate in topological order. At gate r the list already has r entries,
so every reference in the gate is in range. -/
def Circuit.eval (C : Circuit n) (x : Fin n → Bool) : Bool :=
  let values := (List.finRange C.size).foldl
    (fun prior i => prior ++ [(C.gate i).eval x prior]) ([] : List Bool)
  values.getD C.output.val false

def Circuit.depth (C : Circuit n) : ℕ :=
  let levels := (List.finRange C.size).foldl
    (fun prior i => prior ++ [(C.gate i).level prior]) ([] : List ℕ)
  levels.foldl max 0

/-! ## A single deterministic logspace transducer generating the family -/

open Turing

inductive InputSymbol where
  | leftEnd
  | one
  | rightEnd

/-- The read-only input is the unary string of length n between two endmarkers. -/
def scanned (n pos : ℕ) : InputSymbol :=
  if pos = 0 then .leftEnd else if pos ≤ n then .one else .rightEnd

def moveInput (n pos : ℕ) : Option Dir → ℕ
  | none => pos
  | some .left => pos - 1
  | some .right => min (pos + 1) (n + 1)

structure Action (states letters : ℕ) where
  nextState : Option (Fin states)
  inputMove : Option Dir
  workWrite : Option (Fin letters)
  workMove : Option Dir
  emit : Option Bool

/-- The finite table sees only the state and the two scanned symbols.
The output stream is write-only. -/
structure Generator where
  states : ℕ
  letters : ℕ
  start : Fin states
  table : Fin states → InputSymbol → Option (Fin letters) → Action states letters

structure Config (M : Generator) where
  state : Option (Fin M.states)
  inputPos : ℕ
  work : Tape (Option (Fin M.letters))
  workPos : ℤ
  outputRev : List Bool

def Generator.initial (M : Generator) : Config M where
  state := some M.start
  inputPos := 0
  work := Tape.mk₁ []
  workPos := 0
  outputRev := []

/-- A missing state means the machine has halted. The work head position
is recorded for measuring space and cannot be inspected by the table. -/
def Generator.step (M : Generator) (n : ℕ) (c : Config M) : Config M :=
  match c.state with
  | none => c
  | some q =>
    let a := M.table q (scanned n c.inputPos) c.work.head
    let w := c.work.write a.workWrite
    { state := a.nextState
      inputPos := moveInput n c.inputPos a.inputMove
      work := match a.workMove with
        | none => w
        | some dir => w.move dir
      workPos := match a.workMove with
        | none => c.workPos
        | some .left => c.workPos - 1
        | some .right => c.workPos + 1
      outputRev := match a.emit with
        | none => c.outputRev
        | some b => b :: c.outputRev }

def Generator.run (M : Generator) (n t : ℕ) : Config M :=
  (M.step n)^[t] M.initial

/-- The shift by two keeps the logarithmic bound positive at lengths zero and one. -/
def logScale (n : ℕ) : ℕ := Nat.log2 (n + 2)

/-- On input 1ⁿ the generator must halt with the entire description of Cₙ.
At every step the work head stays within O(log(n+2)) cells of the origin. -/
def LogspaceUniform (C : (n : ℕ) → Circuit n) : Prop :=
  ∃ (M : Generator) (a : ℕ), 1 ≤ a ∧ ∀ n : ℕ, ∃ t : ℕ,
    (M.run n t).state = none ∧
    (M.run n t).outputRev.reverse = (C n).description ∧
    ∀ s : ℕ, s ≤ t → (M.run n s).workPos.natAbs ≤ a * logScale n

def InNC (L : List Bool → Prop) : Prop :=
  ∃ (C : (n : ℕ) → Circuit n) (a d k : ℕ),
    1 ≤ a ∧ 1 ≤ d ∧ 1 ≤ k ∧ LogspaceUniform C ∧
    (∀ n, (C n).size ≤ a * (n + 1) ^ d ∧ (C n).depth ≤ a * (logScale n) ^ k) ∧
    ∀ x : List Bool, (C x.length).eval x.get = true ↔ L x

theorem main : InNC CCV := by
  sorry

end OMA.S_e_ccv_nc
