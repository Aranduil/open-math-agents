import Mathlib

/-!
# Is TC0 strictly weaker than NC1?

Source: R. Impagliazzo, R. Paturi, M. E. Saks, Size-depth tradeoffs for threshold circuits,
SIAM J. Comput. 26 (1997); S. Jukna, Boolean Function Complexity, Springer 2012;
https://eccc.weizmann.ac.il/report/2026/039/.
Problem: https://lefttosolve.com/cs/p/tc0-vs-nc1
Credit: @nlhoahiep

Is there a Boolean function family computable by polynomial-size formulas (NC1) that, for every
fixed depth `d` and polynomial size bound, cannot be computed by depth-`d` circuits of AND, OR,
NOT and MAJORITY gates of that size (nonuniform TC0 ≠ NC1)?

Conventions:
* A family is a function `f n : {0,1}^n → {0,1}` for every `n`; both classes are nonuniform.
* Formulas have constants and variables at the leaves and fan-in-2 AND and OR and fan-in-1 NOT
  inside; the size is the number of nodes. Polynomial-size formulas are exactly nonuniform NC1.
* A threshold circuit on `n` inputs is a list of gates: AND, OR and MAJORITY of any finite list of
  earlier wires, and NOT of one earlier wire. Wire `i < n` is input `i`, wires `n` and `n + 1` are
  the constants `false` and `true`, and wire `n + 2 + j` is gate `j`; one wire is the output.
* MAJORITY is true when more than half of its listed wires are true. A wire may be listed several
  times. (With the free constants, the convention "at least half" gives the same class.)
* The size counts gates and wires (each gate costs one plus the length of its list), so repeated
  wires are paid for. The depth is the largest number of gates on a path to the output; NOT gates
  count too, which changes the depth by a constant factor only.
* `main` states that some family has polynomial-size formulas but, for no `d, c, k`, circuits of
  depth at most `d` and size at most `c (n + 1)^k` for all `n`. Its negation answers the question
  too.
-/

namespace OMA.S_tc0_vs_nc1

/-- Boolean formulas over the variables `V`. -/
inductive Formula (V : Type)
  | const (b : Bool)
  | var (v : V)
  | not (F : Formula V)
  | and (F G : Formula V)
  | or (F G : Formula V)

/-- The value of a formula at `x`. -/
def Formula.eval {V : Type} (x : V → Bool) : Formula V → Bool
  | .const b => b
  | .var v => x v
  | .not F => !F.eval x
  | .and F G => F.eval x && G.eval x
  | .or F G => F.eval x || G.eval x

/-- The size of a formula: its number of nodes. -/
def Formula.size {V : Type} : Formula V → ℕ
  | .const _ => 1
  | .var _ => 1
  | .not F => F.size + 1
  | .and F G => F.size + G.size + 1
  | .or F G => F.size + G.size + 1

/-- A gate of a threshold circuit, with the wires it reads. -/
inductive Gate
  | and (ws : List ℕ)
  | or (ws : List ℕ)
  | maj (ws : List ℕ)
  | not (w : ℕ)

/-- The wires a gate reads. -/
def Gate.wires : Gate → List ℕ
  | .and ws => ws
  | .or ws => ws
  | .maj ws => ws
  | .not w => [w]

/-- The value of a gate, given the values `v` of the wires before it. -/
def Gate.eval (v : List Bool) : Gate → Bool
  | .and ws => ws.all fun w => v.getD w false
  | .or ws => ws.any fun w => v.getD w false
  | .maj ws => decide (ws.length < 2 * ws.countP fun w => v.getD w false)
  | .not w => !v.getD w false

/-- A circuit: its gates in order and its output wire. -/
structure Circuit where
  gates : List Gate
  out : ℕ

/-- On `n` inputs, every gate reads only earlier wires and the output is a wire. -/
def Circuit.Valid (C : Circuit) (n : ℕ) : Prop :=
  (∀ j : Fin C.gates.length, ∀ w ∈ C.gates[j].wires, w < n + 2 + j.val) ∧
    C.out < n + 2 + C.gates.length

/-- The output of the circuit on input `x`. -/
def Circuit.eval (C : Circuit) (x : List Bool) : Bool :=
  (C.gates.foldl (fun v g => v ++ [g.eval v]) (x ++ [false, true])).getD C.out false

/-- The size of a circuit: its gates and their incoming wires. -/
def Circuit.size (C : Circuit) : ℕ :=
  (C.gates.map fun g => 1 + g.wires.length).sum

/-- The depth of the circuit on `n` inputs: the largest number of gates on a path to the output. -/
def Circuit.depth (C : Circuit) (n : ℕ) : ℕ :=
  (C.gates.foldl (fun d g => d ++ [(g.wires.map fun w => d.getD w 0).foldr max 0 + 1])
    (List.replicate (n + 2) 0)).getD C.out 0

/-- The family `f` has formulas of size polynomial in `n` (nonuniform NC1). -/
def InNC1 (f : (n : ℕ) → (Fin n → Bool) → Bool) : Prop :=
  ∃ c k : ℕ, ∀ n, ∃ F : Formula (Fin n), F.size ≤ c * (n + 1) ^ k ∧ ∀ x, F.eval x = f n x

/-- The family `f` has threshold circuits of constant depth and size polynomial in `n`
(nonuniform TC0). -/
def InTC0 (f : (n : ℕ) → (Fin n → Bool) → Bool) : Prop :=
  ∃ d c k : ℕ, ∀ n, ∃ C : Circuit, C.Valid n ∧ C.depth n ≤ d ∧ C.size ≤ c * (n + 1) ^ k ∧
    ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f n x

/-- Some Boolean function family is in NC1 but not in TC0. (A proof of the negation answers the
question too.) -/
theorem main : ∃ f : (n : ℕ) → (Fin n → Bool) → Bool, InNC1 f ∧ ¬ InTC0 f := by
  sorry

end OMA.S_tc0_vs_nc1
