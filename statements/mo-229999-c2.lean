-- corrects: mo-229999
import Mathlib

/-!
# Choosing `k` intervals that cover the most elements is solvable in polynomial time

Source: https://mathoverflow.net/questions/229999/the-complexity-of-max-k-interval-selection
Credit: @pankajarm

The source takes `S = {1, …, n}`, lets an interval `INV(a, b)` with `1 ≤ a < b ≤ n` cover the elements
`a, a+1, …, b`, and gives a set `I` of such intervals and a number `k`. The task is to choose `R ⊆ I` with
`|R| = k` that covers the largest number of elements of `S`. The question is whether there is an algorithm
with running time polynomial in `n`, or else whether the problem is NP-hard. The source is also interested
in the version where each element has a weight and the total weight of the covered elements is maximized.

The answer is that there is a polynomial-time algorithm, also for the weighted version. The theorem below
states it with an explicit model of computation.

* Model. `Prog` is a small imperative programming language. Its variables and the cells of its
  two-index arrays hold natural numbers. The commands are assignments, tests `e < f`, and counting
  loops. Expressions use only constants, reading, addition and truncated subtraction. `exec P s` is the
  memory after running the program `P` on the memory `s`, and `cost P s` is the number of executed steps:
  one step for each assignment, each test, each start of a loop and each round of a loop. A program is a
  fixed finite text, so each step evaluates expressions of bounded size. There is no multiplication, so
  one step makes the binary length of the largest stored number grow by at most a constant that depends
  on `P`. For these reasons a polynomial bound for `cost` is a polynomial time bound in the usual sense.
* Statement. There is one program `P` and one constant `C` such that for all `n`, all sets `I` of
  intervals (given to the program as a list without repetitions, in any order), all `k ≤ |I|` and all
  weights `w`, the program selects a set `R ⊆ I` with exactly `k` members, no other `R' ⊆ I` with `k`
  members covers a larger total weight, and the program makes at most `C (n+1) (|I|+1)` steps, and also at
  most `C (n+1)³` steps, a bound in `n` alone. If all weights are `1`, then `R` covers the largest possible
  number of elements, which is the original version of the problem.

The input is put in the memory by `input`: the variables `0`, `1`, `2` hold `n`, `|I|`, `k`, array `0`
holds the weights and array `1` holds the endpoints of the intervals; all other cells are `0`. The output
is read off by `selected`: the interval number `j` of the list is selected if the cell `(0, j)` of array `2`
holds `1`.

The former edition stated only an exchange step: if `A ∈ R`, `B ∈ I`, `B ∉ R` and `A ⊆ B` for finite sets,
then `A` can be replaced by `B` without losing covered elements. It had no intervals, no optimal choice, no
algorithm and no running time.

Conventions and scope. If `k > |I|`, no set `R ⊆ I` with `k` members exists, so `k ≤ |I|` is assumed. The
weights are natural numbers; nonnegative rational weights reduce to them by a common denominator.
-/

namespace OMA.S_mo_229999_c2

/-- The memory of a program: numbered variables, and numbered arrays with two indices. -/
structure State where
  /-- the value of a variable -/
  var : ℕ → ℕ
  /-- `arr A i j` is the content of the cell `(i, j)` of the array number `A` -/
  arr : ℕ → ℕ → ℕ → ℕ

/-- Store the value `v` in the variable `x`. -/
def State.setVar (s : State) (x v : ℕ) : State :=
  { s with var := fun y => if y = x then v else s.var y }

/-- Store the value `v` in the cell `(i, j)` of the array `A`. -/
def State.setArr (s : State) (A i j v : ℕ) : State :=
  { s with arr := fun B i' j' => if B = A ∧ i' = i ∧ j' = j then v else s.arr B i' j' }

/-- Expressions. -/
inductive Expr where
  | num (n : ℕ)
  | var (x : ℕ)
  | get (A : ℕ) (i j : Expr)
  | add (e f : Expr)
  | sub (e f : Expr)

/-- The value of an expression; `sub` is subtraction cut off at `0`. -/
def Expr.eval (s : State) : Expr → ℕ
  | num n => n
  | var x => s.var x
  | get A i j => s.arr A (i.eval s) (j.eval s)
  | add e f => e.eval s + f.eval s
  | sub e f => e.eval s - f.eval s

/-- Programs. -/
inductive Prog where
  /-- do nothing -/
  | skip
  /-- `x := e` -/
  | set (x : ℕ) (e : Expr)
  /-- `A[i, j] := e` -/
  | put (A : ℕ) (i j e : Expr)
  /-- first `p`, then `q` -/
  | seq (p q : Prog)
  /-- if `e < f` then `p` else `q` -/
  | ifLt (e f : Expr) (p q : Prog)
  /-- for `x = 0, 1, …, e - 1` do `p`, where `e` is evaluated once, at the start -/
  | loop (x : ℕ) (e : Expr) (p : Prog)

/-- The memory after the first `N` rounds of a loop with counter `x` and body `body`. -/
def rounds (body : State → State) (x : ℕ) (s : State) : ℕ → State
  | 0 => s
  | N + 1 => body ((rounds body x s N).setVar x N)

/-- The memory after running a program. -/
def exec : Prog → State → State
  | .skip, s => s
  | .set x e, s => s.setVar x (e.eval s)
  | .put A i j e, s => s.setArr A (i.eval s) (j.eval s) (e.eval s)
  | .seq p q, s => exec q (exec p s)
  | .ifLt e f p q, s => if e.eval s < f.eval s then exec p s else exec q s
  | .loop x e p, s => rounds (exec p) x s (e.eval s)

/-- The number of steps that a program makes. -/
def cost : Prog → State → ℕ
  | .skip, _ => 1
  | .set _ _, _ => 1
  | .put _ _ _ _, _ => 1
  | .seq p q, s => cost p s + cost q (exec p s)
  | .ifLt e f p q, s => 1 + if e.eval s < f.eval s then cost p s else cost q s
  | .loop x e p, s =>
      1 + ∑ i ∈ Finset.range (e.eval s), (1 + cost p ((rounds (exec p) x s i).setVar x i))

/-- The memory that holds the input: `n`, the list `I` of intervals `(a, b)`, the number `k` and the
weights `w 1, …, w n`. -/
def input (n : ℕ) (I : List (ℕ × ℕ)) (k : ℕ) (w : ℕ → ℕ) : State where
  var x := if x = 0 then n else if x = 1 then I.length else if x = 2 then k else 0
  arr A i j :=
    if A = 0 ∧ i = 0 ∧ 1 ≤ j ∧ j ≤ n then w j
    else if A = 1 ∧ i = 0 then (I.getD j (0, 0)).1
    else if A = 1 ∧ i = 1 then (I.getD j (0, 0)).2
    else 0

/-- The set of intervals that is read off from the memory `s` as the output. -/
def selected (I : List (ℕ × ℕ)) (s : State) : Finset (ℕ × ℕ) :=
  ((Finset.range I.length).filter (fun j => s.arr 2 0 j = 1)).image (fun j => I.getD j (0, 0))

/-- The set of elements covered by a set of intervals; `(a, b)` covers `a, a+1, …, b`. -/
def covered (R : Finset (ℕ × ℕ)) : Finset ℕ :=
  R.biUnion fun p => Finset.Icc p.1 p.2

theorem main : ∃ (P : Prog) (C : ℕ), ∀ (n : ℕ) (I : List (ℕ × ℕ)) (k : ℕ) (w : ℕ → ℕ),
    I.Nodup → (∀ p ∈ I, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n) → k ≤ I.length →
    selected I (exec P (input n I k w)) ⊆ I.toFinset ∧
    (selected I (exec P (input n I k w))).card = k ∧
    (∀ R' ⊆ I.toFinset, R'.card = k →
      ∑ x ∈ covered R', w x ≤ ∑ x ∈ covered (selected I (exec P (input n I k w))), w x) ∧
    ((∀ x ∈ Finset.Icc 1 n, w x = 1) → ∀ R' ⊆ I.toFinset, R'.card = k →
      (covered R').card ≤ (covered (selected I (exec P (input n I k w)))).card) ∧
    cost P (input n I k w) ≤ C * (n + 1) * (I.length + 1) ∧
    cost P (input n I k w) ≤ C * (n + 1) ^ 3 := by
  sorry

end OMA.S_mo_229999_c2
