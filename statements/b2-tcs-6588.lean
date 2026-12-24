import Mathlib

/-!
# Polylogarithmic approximation for Directed Steiner Tree

Source: https://vaclavrozhon.github.io/TCS500/catalog.csv
Reference: TCS500 (TCS-6588),
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupC/Reductions.lean#L54
Credit: @sbkoth

Open problem: does there exist a uniform randomized polynomial-time algorithm achieving an
`O(log^C k)`-approximation for Directed Steiner Tree (with nonnegative rational arc costs and
`k ≥ 1` terminals)?

Conventions:
* A Directed Steiner Tree instance `DSTInstance` consists of `n ≥ 1` vertices (`Fin n`),
  a root `root : Fin n`, a nonempty set of terminals `terms : Finset (Fin n)`, and a finite
  list of directed arcs `arcs : List (Fin n × Fin n × ℚ)` with nonnegative rational costs
  (`∀ a ∈ arcs, 0 ≤ a.2.2`).
* A subset of arc indices `F : Finset (Fin arcs.length)` is feasible if every terminal
  `t ∈ terms` is reachable from `root` via directed arcs in `F`.
* `optCost I` is the infimum of total arc costs over all feasible arc subsets of `I`.
* `encInstance I` uses exact self-delimiting binary encodings of `n`, `root`, `terms`,
  and each arc `(u, v, cost)` (numerator sign + magnitude + positive denominator).
* Deterministic polynomial-time computation with explicit uniform random coins is modeled by
  `Turing.TM2ComputableInPolyTime` on `List Bool` with finite stack alphabets
  `∀ k, Finite (machine.tm.Γ k)` and `r = coinPoly.eval (encInstance I).length` random bits.
* Every execution must output a valid feasible arc index set (via `encNatList`), and with
  probability at least `2/3` over the uniform coin string its cost is at most
  `a * (log₂(k + 2))^C * optCost I`.
* `main` states the affirmative answer. (A proof of either `main` or its negation resolves
  the problem.)
-/

namespace OMA.S_b2_tcs_6588

/-- A Directed Steiner Tree instance with nonnegative rational arc costs. -/
structure DSTInstance where
  /-- Number of vertices (`≥ 1`). -/
  n : ℕ
  /-- The graph is nonempty. -/
  hn : 0 < n
  /-- Designated root vertex. -/
  root : Fin n
  /-- Nonempty set of terminal vertices. -/
  terms : Finset (Fin n)
  /-- At least one terminal. -/
  ht : terms.Nonempty
  /-- Directed arcs `(u, v, cost)` (parallel arcs allowed, indexed by list position). -/
  arcs : List (Fin n × Fin n × ℚ)
  /-- All arc costs are nonnegative. -/
  hnonneg : ∀ a ∈ arcs, 0 ≤ a.2.2

/-- Reachability from `root` to `t` using only arcs with indices in `F`. -/
def ReachableIn (I : DSTInstance) (F : Finset (Fin I.arcs.length)) (t : Fin I.n) : Prop :=
  Relation.ReflTransGen
    (fun u v => ∃ i ∈ F, (I.arcs.get i).1 = u ∧ (I.arcs.get i).2.1 = v)
    I.root t

/-- `F` is a feasible arc subset for `I` iff every terminal is reachable from `root` in `F`. -/
def IsFeasible (I : DSTInstance) (F : Finset (Fin I.arcs.length)) : Prop :=
  ∀ t ∈ I.terms, ReachableIn I F t

/-- Total rational cost of arc subset `F`. -/
def arcCostSum (I : DSTInstance) (F : Finset (Fin I.arcs.length)) : ℝ :=
  ∑ i ∈ F, ((I.arcs.get i).2.2 : ℝ)

/-- Optimal cost of a feasible Directed Steiner Tree instance. -/
noncomputable def optCost (I : DSTInstance) : ℝ :=
  sInf {c : ℝ | ∃ F : Finset (Fin I.arcs.length), IsFeasible I F ∧ arcCostSum I F = c}

/-- Self-delimiting binary encoding of a natural number. -/
def encNat (n : ℕ) : List Bool :=
  (Nat.bits n).flatMap (fun b => [true, b]) ++ [false, false]

/-- Self-delimiting binary encoding of a rational number (sign, |num|, den). -/
def encRat (q : ℚ) : List Bool :=
  decide (q.num < 0) :: encNat q.num.natAbs ++ encNat q.den

/-- Self-delimiting binary encoding of a list of natural numbers. -/
def encNatList (xs : List ℕ) : List Bool :=
  xs.flatMap (fun x => true :: encNat x) ++ [false]

/-- Exact binary encoding of a Directed Steiner Tree instance. -/
def encInstance (I : DSTInstance) : List Bool :=
  encNat I.n ++ encNat I.root.val ++
    encNatList ((List.finRange I.n).filter (fun v => decide (v ∈ I.terms)) |>.map Fin.val) ++
    I.arcs.flatMap (fun a => true :: encNat a.1.val ++ encNat a.2.1.val ++ encRat a.2.2) ++
    [false]

/-- Deterministic polynomial-time computability on Boolean strings via a finite-alphabet TM2
machine. -/
def PolyTime (f : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) f,
    ∀ k, Finite (machine.tm.Γ k)

/-- Decode check: `L` lists valid indices in `Fin I.arcs.length` forming a subset `F`. -/
def DecodesTo (I : DSTInstance) (L : List ℕ) (F : Finset (Fin I.arcs.length)) : Prop :=
  (∀ idx ∈ L, idx < I.arcs.length) ∧
  ∀ i : Fin I.arcs.length, i.val ∈ L ↔ i ∈ F

/-- Does Directed Steiner Tree admit a uniform randomized polynomial-time
`O((log₂(k + 2))^C)`-approximation algorithm? (A proof of either this statement or its
negation resolves the problem.) -/
theorem main :
    ∃ (a C : ℕ) (A : List Bool → List Bool) (coinPoly : Polynomial ℕ),
      1 ≤ a ∧ 1 ≤ C ∧ PolyTime A ∧
      ∀ I : DSTInstance,
        (∃ F : Finset (Fin I.arcs.length), IsFeasible I F) →
        let enc := encInstance I
        let r := coinPoly.eval enc.length
        let k := I.terms.card
        (∀ coins : Fin r → Bool,
          ∃ (L : List ℕ) (F : Finset (Fin I.arcs.length)),
            A (enc ++ List.ofFn coins) = encNatList L ∧
            DecodesTo I L F ∧
            IsFeasible I F) ∧
        letI := Classical.decPred (fun coins : Fin r → Bool =>
          ∃ (L : List ℕ) (F : Finset (Fin I.arcs.length)),
            A (enc ++ List.ofFn coins) = encNatList L ∧
            DecodesTo I L F ∧
            IsFeasible I F ∧
            arcCostSum I F ≤ (a : ℝ) * (Real.logb 2 ((k : ℝ) + 2)) ^ C * optCost I)
        2 * (2 : ℝ) ^ r ≤
          3 * ((Finset.univ.filter (fun coins : Fin r → Bool =>
            ∃ (L : List ℕ) (F : Finset (Fin I.arcs.length)),
              A (enc ++ List.ofFn coins) = encNatList L ∧
              DecodesTo I L F ∧
              IsFeasible I F ∧
              arcCostSum I F ≤ (a : ℝ) * (Real.logb 2 ((k : ℝ) + 2)) ^ C * optCost I)).card : ℝ) := by
  sorry

end OMA.S_b2_tcs_6588
