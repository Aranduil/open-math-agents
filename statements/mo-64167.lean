import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Set.Defs

/-!
# A four-coach, eight-place secretary game

Source: https://mathoverflow.net/questions/64167
Credit: miked (question), @siddsg7 (answer).

The rules alone specify neither utilities nor beliefs. Here is a
parametric solution. Start with eight vacancies each and the known
number of auditions. A coach can offer or pass. A full coach is ignored.
A singer takes the highest-ranked offer or leaves. Current public state
can encode rankings so far, rosters, signals about talent and learning.
A finite hidden draw models correlated uncertainty about singer priority,
rival bids, rewards and the next state. Its conditional distribution is
part of the input. The public transition depends on the assignment.
The time index t in stage data means there are t further auditions
after this one. Rewards include any terminal valuation of the teams.

First, for any specified rival behavior, compare expected returns from
offering and passing, including the cost of losing a slot. This is a
best response even against alternatives with access to the entire past
and their own randomization. Second, with publicly known singer rankings
there is an explicit pure simultaneous equilibrium: process the list
from last preference to first, replacing the provisional winner whenever
the next eligible coach prefers winning. Recompute that table backwards
in time. Neither solution needs a universal fraction of singers to skip.
-/

namespace OMA.S_mo_64167
noncomputable section
abbrev Coach := Fin 4
abbrev Seats := Coach → ℕ
abbrev Bids := Coach → Bool
abbrev Win := Option Coach
abbrev Values (n : ℕ) := ℕ → Seats → Fin n → ℝ
abbrev Orders (n : ℕ) := ℕ → Seats → Fin n → List Coach
abbrev Rivals (n m : ℕ) := ℕ → Seats → Fin n → Fin m → Bids
abbrev Plan (n : ℕ) := ℕ → Seats → Fin n → Bool
abbrev Past (n m : ℕ) := List (Seats × Fin n × Fin m × Bool × Win)
abbrev Strategy (n m : ℕ) := ℕ → Seats → Fin n → Past n m → ℝ
variable {n m : ℕ}

def initial : Seats := fun _ => 8

def winner (c : Seats) (a : Bids) : List Coach → Win
  | [] => none
  | i :: l => if 0 < c i ∧ a i then some i else winner c a l

def afterWin (c : Seats) (w : Win) : Seats :=
  fun i => if w = some i then c i - 1 else c i

structure Show (n m : ℕ) where
  prob : ℕ → Seats → Fin n → Fin m → ℝ
  pos : ∀ t c s r, 0 ≤ prob t c s r
  total : ∀ t c s, ∑ r, prob t c s r = 1
  priority : ℕ → Seats → Fin n → Fin m → List Coach
  ranking : ∀ t c s r, (priority t c s r).Perm (List.finRange 4)
  pay : ℕ → Seats → Fin n → Fin m → Win → Coach → ℝ
  next : ℕ → Seats → Fin n → Fin m → Win → Fin n
  terminal : Seats → Fin n → Coach → ℝ

def legal (d : Strategy n m) := ∀ t c s h, d t c s h ∈ Set.Icc (0:ℝ) 1

def follow (p : Plan n) : Strategy n m :=
  fun t c s _ => if p t c s then 1 else 0

def stage (G : Show n m) (i : Coach) (B : Rivals n m)
    (t : ℕ) (c : Seats) (s : Fin n) (b : Bool)
    (V : Fin m → Win → ℝ) : ℝ :=
  ∑ r, let w := winner c (Function.update (B t c s r) i b) (G.priority t c s r)
       G.prob t c s r * (G.pay t c s r w i + V r w)

def play (G : Show n m) (i : Coach) (B : Rivals n m) (d : Strategy n m) :
    ℕ → Seats → Fin n → Past n m → ℝ
  | 0, c, s, _ => G.terminal c s i
  | t+1, c, s, h =>
    let run := fun b => stage G i B t c s b fun r w =>
      play G i B d t (afterWin c w) (G.next t c s r w) ((c,s,r,b,w) :: h)
    (1 - d t c s h) * run false + d t c s h * run true

def score (G : Show n m) (i : Coach) (B : Rivals n m)
    (t : ℕ) (c : Seats) (s : Fin n) (V : Seats → Fin n → ℝ) (b : Bool) : ℝ :=
  stage G i B t c s b fun r w => V (afterWin c w) (G.next t c s r w)

def opt (G : Show n m) (i : Coach) (B : Rivals n m) : Values n
  | 0,c,s => G.terminal c s i
  | t+1,c,s =>
    let F := score G i B t c s (opt G i B t)
    max (F false) (F true)

def response (G : Show n m) (i : Coach) (B : Rivals n m) : Plan n :=
  fun t c s =>
    let F := score G i B t c s (opt G i B t)
    decide (F false ≤ F true)

def offer (c : Seats) (u : Win → Coach → ℝ) : List Coach → Bids
  | [] => fun _ => false
  | i :: l =>
    let a := offer c u l
    Function.update a i (decide (0 < c i ∧ u (winner c a l) i ≤ u (some i) i))

def returns (G : Show n m) (t : ℕ) (c : Seats) (s : Fin n)
    (V : Seats → Fin n → Coach → ℝ) (w : Win) (i : Coach) :=
  ∑ r, G.prob t c s r * (G.pay t c s r w i + V (afterWin c w) (G.next t c s r w) i)

def backward (G : Show n m) (L : Orders n) : ℕ → Seats → Fin n → Coach → ℝ
  | 0,c,s => G.terminal c s
  | t+1,c,s =>
    let u := returns G t c s (backward G L t)
    u (winner c (offer c u (L t c s)) (L t c s))

def profile (G : Show n m) (L : Orders n) : Rivals n m :=
  fun t c s _ => offer c (returns G t c s (backward G L t)) (L t c s)

def chosen (G : Show n m) (L : Orders n) (i : Coach) : Plan n :=
  fun t c s => offer c (returns G t c s (backward G L t)) (L t c s) i

def optimal (G : Show n m) (i : Coach) (B : Rivals n m) (P : Plan n) :=
  legal (follow P : Strategy n m) ∧
  ∀ (d : Strategy n m), legal d → ∀ T c s h,
    play G i B d T c s h ≤ play G i B (follow P) T c s h

def Claim : Prop := ∀ (n m : ℕ) (G : Show n m),
  (∀ (i : Coach) (B : Rivals n m), optimal G i B (response G i B)) ∧
  (∀ L : Orders n, (∀ t c s r, G.priority t c s r = L t c s) →
    (∀ t c s, (L t c s).Nodup) →
    ∀ i : Coach, optimal G i (profile G L) (chosen G L i))

end

theorem main : Claim := by
  sorry

end OMA.S_mo_64167
