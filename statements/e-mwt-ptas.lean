import Mathlib

/-!
# A PTAS for minimum-weight triangulation

Source: https://arxiv.org/abs/2612.07305
Credit: @sbkoth

Open problem: given `n` points in the Euclidean plane (with integer coordinates), is there a
polynomial-time approximation scheme (PTAS) for the minimum-weight triangulation (MWT) — i.e.,
for every fixed rational `ε > 0`, a deterministic polynomial-time algorithm that outputs a
triangulation of the point set whose total Euclidean edge length is at most `(1 + ε)` times
the minimum possible?

Conventions:
* Points are given as an injective map `pts : Fin n → ℤ × ℤ` with `n ≥ 3`, not all collinear
  (standard binary encoding `encPoints`, so polynomial time means polynomial in `n` and the
  bit length of the coordinates).
* A triangulation is characterized equivalently as a maximal (under inclusion) set `E` of
  ordered pairs `(i, j)` with `i < j` such that:
  1. No third point `pts m` (`m ≠ i, m ≠ j`) lies on the closed segment `[pts i, pts j]`.
  2. For any two distinct edges `(i, j), (k, l) ∈ E`, the open segments `(pts i, pts j)` and
     `(pts k, pts l)` are disjoint.
  3. Every pair `i < j` not in `E` either contains a third point on its closed segment or has
     its open segment properly intersecting the open segment of some edge in `E`.
* Edge length is the Euclidean distance in `ℝ²`, and `mwtOpt pts` is the infimum of total
  edge lengths over all triangulations of `pts`.
* Deterministic polynomial-time computability (`PolyTime`) is modeled by Mathlib's
  `Turing.TM2ComputableInPolyTime` on `List Bool` with finite stack alphabets
  `∀ k, Finite (machine.tm.Γ k)`.
* `main` states the affirmative answer. (A proof of either `main` or its negation resolves
  the problem.)
-/

namespace OMA.S_e_mwt_ptas

/-- Embed an integer lattice point into `ℝ × ℝ`. -/
def toR2 (p : ℤ × ℤ) : ℝ × ℝ :=
  ((p.1 : ℝ), (p.2 : ℝ))

/-- Euclidean distance between two integer points in the plane. -/
noncomputable def euclidDist (p q : ℤ × ℤ) : ℝ :=
  Real.sqrt (((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2)

/-- Open line segment between `p` and `q` in `ℝ²`. -/
def openSeg (p q : ℤ × ℤ) : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ | ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    x.1 = (1 - t) * (p.1 : ℝ) + t * (q.1 : ℝ) ∧
    x.2 = (1 - t) * (p.2 : ℝ) + t * (q.2 : ℝ)}

/-- Closed line segment between `p` and `q` in `ℝ²`. -/
def closedSeg (p q : ℤ × ℤ) : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    x.1 = (1 - t) * (p.1 : ℝ) + t * (q.1 : ℝ) ∧
    x.2 = (1 - t) * (p.2 : ℝ) + t * (q.2 : ℝ)}

/-- Three points in `ℤ²` are collinear (zero 2D cross product). -/
def collinear3 (p q r : ℤ × ℤ) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)

/-- All points in `pts` lie on a single line. -/
def AllCollinear {n : ℕ} (pts : Fin n → ℤ × ℤ) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ ∀ k : Fin n, collinear3 (pts i) (pts j) (pts k)

/-- A valid edge between two vertices contains no third input point on its closed segment. -/
def EmptySeg {n : ℕ} (pts : Fin n → ℤ × ℤ) (i j : Fin n) : Prop :=
  i < j ∧ ∀ m : Fin n, m ≠ i → m ≠ j → toR2 (pts m) ∉ closedSeg (pts i) (pts j)

/-- Two edges cross if their open segments share a point. -/
def EdgesCross {n : ℕ} (pts : Fin n → ℤ × ℤ) (e₁ e₂ : Fin n × Fin n) : Prop :=
  ∃ x : ℝ × ℝ, x ∈ openSeg (pts e₁.1) (pts e₁.2) ∧ x ∈ openSeg (pts e₂.1) (pts e₂.2)

/-- A set of edges `E` is a triangulation of `pts` iff it is a maximal pairwise non-crossing
set of empty segments between distinct points. -/
def IsTriangulation {n : ℕ} (pts : Fin n → ℤ × ℤ) (E : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ E, EmptySeg pts e.1 e.2) ∧
  (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ¬ EdgesCross pts e₁ e₂) ∧
  (∀ i j : Fin n, EmptySeg pts i j → (i, j) ∉ E →
    ∃ e ∈ E, EdgesCross pts (i, j) e)

/-- Total Euclidean length of the edges in `E`. -/
noncomputable def triWeight {n : ℕ} (pts : Fin n → ℤ × ℤ) (E : Finset (Fin n × Fin n)) : ℝ :=
  ∑ e ∈ E, euclidDist (pts e.1) (pts e.2)

/-- Minimum total Euclidean edge length of a triangulation of `pts`. -/
noncomputable def mwtOpt {n : ℕ} (pts : Fin n → ℤ × ℤ) : ℝ :=
  sInf {w : ℝ | ∃ E : Finset (Fin n × Fin n), IsTriangulation pts E ∧ triWeight pts E = w}

/-- Self-delimiting binary encoding of a natural number. -/
def encNat (n : ℕ) : List Bool :=
  (Nat.bits n).flatMap (fun b => [true, b]) ++ [false, false]

/-- Self-delimiting binary encoding of an integer (sign bit followed by magnitude). -/
def encInt (z : ℤ) : List Bool :=
  decide (z < 0) :: encNat z.natAbs

/-- Unambiguous binary encoding of a finite list of integer points. -/
def encPoints {n : ℕ} (pts : Fin n → ℤ × ℤ) : List Bool :=
  encNat n ++ (List.ofFn (fun i : Fin n => encInt (pts i).1 ++ encInt (pts i).2)).flatten

/-- Unambiguous binary encoding of a list of index pairs (triangulation edges). -/
def encEdges (L : List (ℕ × ℕ)) : List Bool :=
  L.flatMap (fun e => true :: encNat e.1 ++ encNat e.2) ++ [false]

/-- Deterministic polynomial-time computability on Boolean strings via a finite-alphabet TM2
machine. -/
def PolyTime (f : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) f,
    ∀ k, Finite (machine.tm.Γ k)

/-- Does minimum-weight triangulation on planar integer point sets admit a polynomial-time
`(1 + ε)`-approximation scheme for every fixed `ε > 0`? (A proof of either this statement
or its negation resolves the problem.) -/
theorem main :
    ∀ ε : ℚ, 0 < ε →
      ∃ f : List Bool → List Bool,
        PolyTime f ∧
        ∀ (n : ℕ) (pts : Fin n → ℤ × ℤ),
          3 ≤ n →
          Function.Injective pts →
          ¬ AllCollinear pts →
          ∃ (L : List (ℕ × ℕ)) (E : Finset (Fin n × Fin n)),
            L.Nodup ∧
            f (encPoints pts) = encEdges L ∧
            (∀ p ∈ L, p.1 < n ∧ p.2 < n) ∧
            (∀ i j : Fin n, (i.val, j.val) ∈ L ↔ (i, j) ∈ E) ∧
            IsTriangulation pts E ∧
            triWeight pts E ≤ (1 + (ε : ℝ)) * mwtOpt pts := by
  sorry

end OMA.S_e_mwt_ptas
