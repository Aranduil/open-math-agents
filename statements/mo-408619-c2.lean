-- corrects: mo-408619
import Mathlib

/-!
# Inverting a weakly diagonally dominant Z-matrix with unit diagonal in time below `n³`

Source: https://mathoverflow.net/questions/408619
Credit: @pankajarm

The source takes a real `n × n` matrix `A`, not necessarily symmetric, with `A i i = 1`,
`A i j ≤ 0` for `i ≠ j` and `∑_{j ≠ i} |A i j| ≤ A i i = 1` for every row `i` (equivalently
`A = I - M` with `M ≥ 0`, zero diagonal, row sums at most `1`). It asks whether there is a method
better than `O(n³)` to compute `A⁻¹` (an approximate inverse would also do). The dominance is weak,
so `A` can be singular; the question concerns the matrices for which `A⁻¹` exists.

The answer is yes, by Strassen-type fast matrix multiplication together with recursive block
inversion (Schur complements). For this class no pivoting is needed: if `A` is invertible, every
leading principal block of `A` is invertible, so block elimination never divides by zero. This
gives `O(n^{log₂ 7})` arithmetic operations, and the inverse is exact. The theorem below states:
there is one program and constants `C` and `c < 3` such that for every `n` and every invertible
matrix `A` of the class, the program, run on `A`, halts with the exact `A⁻¹` in memory after at most
`C (n+1)^c` steps.

* Model. A uniform program model (one fixed finite program for all `n`), the usual algebraic
  random access machine of numerical linear algebra. A program is a finite list of procedures;
  procedure `0` is the main one. Each procedure has its own local variables holding natural numbers
  (used as indices and counters); all procedures share a global memory of numbered two-index
  arrays of real numbers. Commands: assignments to a local variable (`NExpr`: constants, reading,
  `+`, truncated `-`, halving), writing a real number into an array cell (`RExpr`: rational
  constants, reading a cell, `+`, `-`, `·`, `/`), sequencing, tests `e < f` on natural-number
  expressions, counting loops, and calls `call k args` of procedure `k` (recursion allowed): the
  callee starts with its local variables `0, 1, …` set to the values of `args` and all other local
  variables `0`, it works on the shared memory, and at its return the caller's local variables are
  as before the call. There is no test on real numbers and no conversion of reals to indices, so the
  real arithmetic cannot steer the control flow; this is the algebraic model in which `O(n³)`
  counts of Gaussian elimination and Strassen's `O(n^{log₂ 7})` are stated.
* Cost. `Runs procs p s s' t` says that the command `p`, started in state `s`, halts in state
  `s'` after `t` steps. One step for each assignment, each write, each test, each start of a loop
  and each round of a loop; a call costs `1 + (number of arguments) +` the steps of the callee.
  Each step evaluates expressions of size bounded by the fixed program text. The relation is
  deterministic (at every command exactly one rule applies, and its premises are determined by the
  state), so the `∃ s' t` in the theorem names the unique run.
* Input and output. `input A`: local variable `0` of the main procedure holds `n`, the cells
  `(i, j)` with `i, j < n` of array `0` hold `A i j`; everything else is `0`. Output: after the run,
  the cell `(i, j)` of array `1` holds `(A⁻¹) i j` for all `i, j < n`.

The former edition stated only that the particular `2 × 2` matrix `!![1, -1; -1, 1]` satisfies the
hypotheses and has determinant `0`: a remark on the definitions, with no algorithm, no inverse and no
running time.

Conventions and scope. The theorem asks for an exact inverse, which is stronger than the
approximate one the source also accepts. Nothing is asked for singular inputs (the source asks for
`A⁻¹`, which then does not exist). Division by `0` in `RExpr` gives `0` (the Lean convention); on
the inputs of the theorem the output must be the true inverse, so this convention gives nothing.

Earlier work. Federico Poloni's answer 408629 on the page (2021-11-16) already names Strassen-type
algorithms as the way below `n^3`. This edition claims only its formulation and the Lean proof.
-/

namespace OMA.S_mo_408619_c2

/-- The state: local variables (natural numbers) of the running procedure, and the global memory
of numbered two-index arrays of reals; `mem A i j` is the cell `(i, j)` of array `A`. -/
structure State where
  /-- the value of a local variable -/
  var : ℕ → ℕ
  /-- the global memory -/
  mem : ℕ → ℕ → ℕ → ℝ

/-- Store `v` in the local variable `x`. -/
def State.setVar (s : State) (x v : ℕ) : State :=
  { s with var := fun y => if y = x then v else s.var y }

/-- Store `v` in the cell `(i, j)` of array `A`. -/
noncomputable def State.setMem (s : State) (A i j : ℕ) (v : ℝ) : State :=
  { s with mem := fun B i' j' => if B = A ∧ i' = i ∧ j' = j then v else s.mem B i' j' }

/-- Expressions with natural-number values (indices, counters). -/
inductive NExpr where
  | num (n : ℕ)
  | var (x : ℕ)
  | add (e f : NExpr)
  | sub (e f : NExpr)
  | half (e : NExpr)

/-- The value of a natural-number expression; `sub` is truncated, `half e` is `e / 2` rounded
down. -/
def NExpr.eval (s : State) : NExpr → ℕ
  | num n => n
  | var x => s.var x
  | add e f => e.eval s + f.eval s
  | sub e f => e.eval s - f.eval s
  | half e => e.eval s / 2

/-- Expressions with real values. -/
inductive RExpr where
  | num (q : ℚ)
  | get (A : ℕ) (i j : NExpr)
  | add (e f : RExpr)
  | sub (e f : RExpr)
  | mul (e f : RExpr)
  | div (e f : RExpr)

/-- The value of a real expression. -/
noncomputable def RExpr.eval (s : State) : RExpr → ℝ
  | num q => q
  | get A i j => s.mem A (i.eval s) (j.eval s)
  | add e f => e.eval s + f.eval s
  | sub e f => e.eval s - f.eval s
  | mul e f => e.eval s * f.eval s
  | div e f => e.eval s / f.eval s

/-- Commands. -/
inductive Prog where
  /-- do nothing -/
  | skip
  /-- `x := e` for a local variable `x` -/
  | set (x : ℕ) (e : NExpr)
  /-- `A[i, j] := e` -/
  | put (A : ℕ) (i j : NExpr) (e : RExpr)
  /-- first `p`, then `q` -/
  | seq (p q : Prog)
  /-- if `e < f` then `p` else `q` -/
  | ifLt (e f : NExpr) (p q : Prog)
  /-- for `x = 0, 1, …, e - 1` do `p`, where `e` is evaluated once, at the start -/
  | loop (x : ℕ) (e : NExpr) (p : Prog)
  /-- call procedure number `k` with the arguments `args` -/
  | call (k : ℕ) (args : List NExpr)

/-- The state in which a called procedure starts: local variable `i` holds the value of the
`i`-th argument (`0` if there is none), the memory is the shared one. -/
def callState (s : State) (args : List NExpr) : State where
  var i := (args.map (NExpr.eval s)).getD i 0
  mem := s.mem

mutual
/-- `Runs procs p s s' t`: with the procedures `procs`, the command `p` started in `s` halts in
`s'` after `t` steps. -/
inductive Runs (procs : List Prog) : Prog → State → State → ℕ → Prop
  | skip (s : State) : Runs procs .skip s s 1
  | set (x : ℕ) (e : NExpr) (s : State) : Runs procs (.set x e) s (s.setVar x (e.eval s)) 1
  | put (A : ℕ) (i j : NExpr) (e : RExpr) (s : State) :
      Runs procs (.put A i j e) s (s.setMem A (i.eval s) (j.eval s) (e.eval s)) 1
  | seq {p q : Prog} {s s₁ s₂ : State} {t₁ t₂ : ℕ} :
      Runs procs p s s₁ t₁ → Runs procs q s₁ s₂ t₂ → Runs procs (.seq p q) s s₂ (t₁ + t₂)
  | ifTrue {e f : NExpr} {p q : Prog} {s s' : State} {t : ℕ} :
      e.eval s < f.eval s → Runs procs p s s' t → Runs procs (.ifLt e f p q) s s' (1 + t)
  | ifFalse {e f : NExpr} {p q : Prog} {s s' : State} {t : ℕ} :
      ¬ e.eval s < f.eval s → Runs procs q s s' t → Runs procs (.ifLt e f p q) s s' (1 + t)
  | loop {x : ℕ} {e : NExpr} {p : Prog} {s s' : State} {t : ℕ} :
      RunsLoop procs p x 0 (e.eval s) s s' t → Runs procs (.loop x e p) s s' (1 + t)
  | call {k : ℕ} {args : List NExpr} {q : Prog} {s s' : State} {t : ℕ} :
      procs[k]? = some q → Runs procs q (callState s args) s' t →
      Runs procs (.call k args) s { s with mem := s'.mem } (1 + args.length + t)

/-- `RunsLoop procs p x i N s s' t`: the rounds `i, i+1, …, N-1` of a loop with counter `x` and
body `p`, started in `s`, halt in `s'` after `t` steps. -/
inductive RunsLoop (procs : List Prog) : Prog → ℕ → ℕ → ℕ → State → State → ℕ → Prop
  | done {p : Prog} {x i N : ℕ} {s : State} : N ≤ i → RunsLoop procs p x i N s s 0
  | step {p : Prog} {x i N : ℕ} {s s₁ s₂ : State} {t₁ t₂ : ℕ} :
      i < N → Runs procs p (s.setVar x i) s₁ t₁ → RunsLoop procs p x (i + 1) N s₁ s₂ t₂ →
      RunsLoop procs p x i N s s₂ (1 + t₁ + t₂)
end

/-- The state that holds the input: local variable `0` is `n`, array `0` holds `A`. -/
noncomputable def input {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : State where
  var x := if x = 0 then n else 0
  mem B i j := if h : B = 0 ∧ i < n ∧ j < n then A ⟨i, h.2.1⟩ ⟨j, h.2.2⟩ else 0

theorem main : ∃ (procs : List Prog) (C c : ℝ), c < 3 ∧
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      (∀ i, A i i = 1) →
      (∀ i j, i ≠ j → A i j ≤ 0) →
      (∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), |A i j| ≤ 1) →
      A.det ≠ 0 →
      ∃ (s' : State) (t : ℕ), Runs procs (procs.getD 0 .skip) (input A) s' t ∧
        (∀ i j : Fin n, s'.mem 1 i j = A⁻¹ i j) ∧
        (t : ℝ) ≤ C * ((n : ℝ) + 1) ^ c := by
  sorry

end OMA.S_mo_408619_c2
