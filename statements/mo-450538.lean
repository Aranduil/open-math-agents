import Mathlib

/-!
# Equiangular piecewise circular knot projections

Source: https://mathoverflow.net/questions/450538 (Ian Agol)
Credit: @asternberg

We give a primitive recursive criterion on all signed subdivided diagram
words, the inversion law, and a two-generator obstruction. Take knot
types represented by the accepted words. The algorithm answers the
diagram problem and does not bound the number of diagrams of a knot.

A traversal tags each ordinary subdivision by 0, each overpass by 1,
each underpass by 2 or 3 according to the sign of the crossing.
An oriented circle or line has equation

    a (x²+y²) + 2 b x + 2 c y + d = 0,     b²+c²−ad = 1.

Its unit normal at p is a p + (b,c). The positive tangent is obtained
by rotating this normal by π/2. A line has a = 0. Subdivide to use
minor arcs, with the same oriented support before and after any plain
or over visit. A positive initial tangent component along the chord
chooses the minor arc. By the inscribed angle theorem, membership in
its interior means being on the support and strictly inside the disk
with this chord as diameter. This also works for segments of lines.

At crossings the incoming and outgoing unit tangents of the lower
strand have opposite components along the upper strand and equal
transverse components. We impose the second common point in addition
to this angle condition. Set infinity = false for a second finite
point, true to also allow three lines through the point at infinity.

A reflection acts on circle coordinates by the Lorentz reflection
below. The obstruction applies to any choice of two generating
reflections, even if neither belongs to the list of diagram arcs.
-/

namespace OMA.S_mo_450538
abbrev Word := List (ℕ × ℕ)
abbrev Turn := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Point := ℝ × ℝ
abbrev Cycle := ℝ × ℝ × ℝ × ℝ

def turns (w : Word) : List Turn :=
  (List.range w.length).map fun i =>
    ((w.getD i (0,0)).1, (w.getD i (0,0)).2,
      (w.getD ((i+1)%w.length) (0,0)).1, (i+w.length-1)%w.length, i)

def legal (w : Word) : Bool :=
  decide (0 < w.length) && w.all fun a =>
    let H := w.filter fun b => b.1 == a.1
    if a.2 == 0 then H.length == 1 else
      H.length == 2 && H.any (fun b => b.2 == 1) &&
        H.any (fun b => b.2 == 2 || b.2 == 3)

noncomputable section
def dot (p q : Point) := p.1*q.1+p.2*q.2
def det (p q : Point) := p.1*q.2-p.2*q.1
def val (A : Cycle) (p : Point) :=
  A.1*dot p p+2*dot (A.2.1,A.2.2.1) p+A.2.2.2
def normal (A : Cycle) (p : Point) : Point :=
  (A.1*p.1+A.2.1,A.1*p.2+A.2.2.1)
def unit (A : Cycle) := A.2.1*A.2.1 + A.2.2.1*A.2.2.1 - A.1*A.2.2.2 = 1

def twice (A B : Cycle) :=
  2*(A.2.1*B.2.1+A.2.2.1*B.2.2.1)-A.1*B.2.2.2-B.1*A.2.2.2
def mirror (A : Cycle) : Function.End Cycle := fun B => B - twice B A • A

def meetsAgain (infinity : Bool) (P : Point) (A B C : Cycle) : Prop :=
  (infinity = true ∧ A.1 = 0 ∧ B.1 = 0 ∧ C.1 = 0) ∨
  ∃ Q : Point, Q ≠ P ∧ val A Q = 0 ∧ val B Q = 0 ∧ val C Q = 0

def angles (A B C : Cycle) (P : Point) : Prop :=
  dot (normal A P) (normal C P) + dot (normal B P) (normal C P) = 0 ∧
  det (normal A P) (normal C P) = det (normal B P) (normal C P)

def localArc (t : Turn) (p q : Point) (L R : Cycle) : Prop :=
  unit R ∧ val R p = 0 ∧ val R q = 0 ∧ 0 < det (normal R p) (q-p) ∧
    (t.2.1 < 2 → L = R)

def inside (p q : Point) (A : Cycle) (x : Point) : Prop :=
  val A x = 0 ∧ 0 < dot (x-p) (q-x)

def apart (p q r s : Point) (A B : Cycle) : Prop :=
  ¬ inside p q A r ∧ ¬ ∃ x, inside p q A x ∧ inside r s B x

def crossing (infinity : Bool) (t u : Turn) (p : Point) (L R C : Cycle) : Prop :=
  (t.1=u.1 ∧ 2 ≤ t.2.1 ∧ u.2.1=1) →
    angles L R C p ∧ meetsAgain infinity p L R C ∧
      (if t.2.1=2 then 0 < det (normal L p) (normal C p)
       else det (normal L p) (normal C p) < 0)

def realizes (infinity : Bool) (w : Word) (P : ℕ → Point) (D : ℕ → Cycle) : Prop :=
  legal w = true ∧
  (∀ t ∈ turns w, localArc t (P t.1) (P t.2.2.1) (D t.2.2.2.1) (D t.2.2.2.2)) ∧
  ∀ t ∈ turns w, ∀ u ∈ turns w,
    (t.1 ≠ u.1 → P t.1 ≠ P u.1) ∧
    crossing infinity t u (P t.1) (D t.2.2.2.1) (D t.2.2.2.2) (D u.2.2.2.2) ∧
    (t ≠ u → apart (P t.1) (P t.2.2.1) (P u.1) (P u.2.2.1)
      (D t.2.2.2.2) (D u.2.2.2.2))

def doublePoint (w : Word) (P : ℕ → Point) (x : Point) : Prop :=
  ∃ t ∈ turns w, ∃ u ∈ turns w, t.1 = u.1 ∧ 2 ≤ t.2.1 ∧ u.2.1 = 1 ∧ x = P t.1

theorem main :
    (∃ test : Bool × Word → Bool, Primrec test ∧
      ∀ i w, test (i,w) = true ↔ ∃ P D, realizes i w P D) ∧
    (∀ (i : Bool) (A B C : Cycle) (P : Point),
      unit C → val A P = 0 → val B P = 0 → val C P = 0 →
      angles A B C P → meetsAgain i P A B C →
      mirror C A = B ∧ mirror C * mirror A * mirror C = mirror B) ∧
    ∀ i w P D, realizes i w P D → ∀ F G : Cycle,
      (∀ t ∈ turns w, mirror (D t.2.2.2.2) ∈ Submonoid.closure {mirror F, mirror G}) →
      ∀ x y z, doublePoint w P x → doublePoint w P y → doublePoint w P z →
        x = y ∨ x = z ∨ y = z := by
  sorry

end
end OMA.S_mo_450538
