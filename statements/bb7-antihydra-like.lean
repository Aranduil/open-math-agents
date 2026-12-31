import Mathlib

/-!
# The first undecided 7-state machine found to behave like Antihydra

Source: the bbchallenge community, https://wiki.bbchallenge.org (machine
`1LG0LD_1RE1RA_1RB1RC_1RC1LD_---0LF_1LC1LF_1LF1LE`).
Problem: https://lefttosolve.com/cs/p/bb7-antihydra-like
Credit: @nlhoahiep

Turing machine with 7 states and 2 symbols on a two-way infinite tape filled with 0, started in
state A; `1RB` means write 1, move right, go to state B. The table:

  state   reads 0   reads 1
  A       1LG       0LD
  B       1RE       1RA
  C       1RB       1RC
  D       1RC       1LD
  E       halt      0LF
  F       1LC       1LF
  G       1LF       1LE

Does it ever halt when started on the blank tape?

Conventions:
* The tape is a function `ℤ → Bool` (`false = 0`, `true = 1`); the head starts at cell 0; moving
  right adds 1 to the head position, moving left subtracts 1.
* The machine halts when it is in state E and reads 0.
* `main` states that it never halts, the expected answer. Its negation (it halts) answers the
  question too.
-/

namespace OMA.S_bb7_antihydra_like

/-- The seven states. -/
inductive State
  | A | B | C | D | E | F | G

/-- The two directions. -/
inductive Dir
  | L | R

/-- The table: the symbol to write, the move and the next state, or `none` for halt. -/
def table : State → Bool → Option (Bool × Dir × State)
  | .A, false => some (true, .L, .G)
  | .A, true => some (false, .L, .D)
  | .B, false => some (true, .R, .E)
  | .B, true => some (true, .R, .A)
  | .C, false => some (true, .R, .B)
  | .C, true => some (true, .R, .C)
  | .D, false => some (true, .R, .C)
  | .D, true => some (true, .L, .D)
  | .E, false => none
  | .E, true => some (false, .L, .F)
  | .F, false => some (true, .L, .C)
  | .F, true => some (true, .L, .F)
  | .G, false => some (true, .L, .F)
  | .G, true => some (true, .L, .E)

/-- A configuration: state, head position and tape. -/
structure Config where
  state : State
  head : ℤ
  tape : ℤ → Bool

/-- The head position after a move. -/
def Dir.move : Dir → ℤ → ℤ
  | .L, p => p - 1
  | .R, p => p + 1

/-- One step of the machine; `none` when it halts. -/
def step (c : Config) : Option Config :=
  (table c.state (c.tape c.head)).map fun (w, d, q) =>
    ⟨q, d.move c.head, Function.update c.tape c.head w⟩

/-- State A on the blank tape. -/
def start : Config := ⟨.A, 0, fun _ => false⟩

/-- The configuration after `n` steps, or `none` if the machine has halted before. -/
def run : ℕ → Option Config
  | 0 => some start
  | n + 1 => (run n).bind step

/-- The machine never halts on the blank tape. (A proof of the negation answers the question
too.) -/
theorem main : ∀ n : ℕ, run n ≠ none := by
  sorry

end OMA.S_bb7_antihydra_like
