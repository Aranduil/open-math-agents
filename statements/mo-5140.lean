import Mathlib

/-!
# Monotone invariants of braid forcing

Problem: mo-5140
Reference: https://mathoverflow.net/questions/5140/monotone-invariants-of-braid-forcing

Are there any other dynamically defined monotone invariants? What if one
“stiffens” the structure, eg. by restricting to area-preserving diffeomorphisms?

Use the marked mapping class description of braid conjugacy classes. For each
finite mark set, take boundary-fixed disk diffeomorphisms up to isotopy relative
to the marks and boundary, and allow conjugation by a change of marking.
The class space includes all finite mark sets.

The dynamical statistic is the indicator that the map has two distinct
interior fixed points. Its infimum among the allowed representatives defines
the braid invariant. Two classes represented by the identity map have the
same minimum topological entropy, namely zero. Distinguishing those classes
ensures the invariant contains information beyond minimum entropy.
-/

open scoped ContDiff unitInterval

namespace OMA.S_mo_5140

noncomputable section

abbrev Plane := ℝ × ℝ

def radiusSq (p : Plane) : ℝ := p.1 ^ 2 + p.2 ^ 2

def disk : Set Plane := {p | radiusSq p ≤ 1}

def line (p v : Plane) (t : ℝ) : Plane := (p.1 + t * v.1, p.2 + t * v.2)

def jacobian (f : Plane → Plane) (p : Plane) : ℝ :=
  deriv (fun t => (f (line p (1, 0) t)).1) 0 *
      deriv (fun t => (f (line p (0, 1) t)).2) 0 -
    deriv (fun t => (f (line p (0, 1) t)).1) 0 *
      deriv (fun t => (f (line p (1, 0) t)).2) 0

structure DiskDiffeomorphism where
  toFun : Plane → Plane
  invFun : Plane → Plane
  mapDisk : Set.MapsTo toFun disk disk
  invMapDisk : Set.MapsTo invFun disk disk
  leftInverse : Set.LeftInvOn invFun toFun disk
  rightInverse : Set.RightInvOn invFun toFun disk
  smooth : ContDiffOn ℝ ∞ toFun disk
  smoothInverse : ContDiffOn ℝ ∞ invFun disk
  fixesBoundary : ∀ p, radiusSq p = 1 → toFun p = p

def AreaPreserving (f : DiskDiffeomorphism) : Prop :=
  ∀ p, radiusSq p < 1 → jacobian f.toFun p = 1

structure MarkedDiffeomorphism where
  map : DiskDiffeomorphism
  marks : Finset Plane
  interior : ∀ p ∈ marks, radiusSq p < 1
  permutes : Set.BijOn map.toFun (↑marks) (↑marks)

/-- A disk isotopy relative to the marked points and the boundary. -/
def RelativeIsotopy (a b : MarkedDiffeomorphism) : Prop :=
  a.marks = b.marks ∧ ∃ path : I → DiskDiffeomorphism,
    Continuous (fun p : I × disk => (path p.1).toFun p.2) ∧
    Set.EqOn (path 0).toFun a.map.toFun disk ∧
    Set.EqOn (path 1).toFun b.map.toFun disk ∧
    ∀ t p, p ∈ a.marks → (path t).toFun p = a.map.toFun p

/-- Change of coordinates for marked mapping classes. -/
def MarkedConjugacy (a b : MarkedDiffeomorphism) : Prop :=
  ∃ g : DiskDiffeomorphism,
    Set.BijOn g.toFun (↑a.marks) (↑b.marks) ∧
    ∀ p ∈ disk, g.toFun (a.map.toFun p) = b.map.toFun (g.toFun p)

/-- Braid conjugacy classes in all strand counts, represented by marked disk maps. -/
def BraidClass := Quot (fun a b => RelativeIsotopy a b ∨ MarkedConjugacy a b)

def braidClass (a : MarkedDiffeomorphism) : BraidClass :=
  Quot.mk _ a

def Represents (f : DiskDiffeomorphism) (b : BraidClass) : Prop :=
  ∃ a : MarkedDiffeomorphism, a.map = f ∧ braidClass a = b

def Forces (allowed : DiskDiffeomorphism → Prop) (b c : BraidClass) : Prop :=
  ∀ f, allowed f → Represents f b → Represents f c

def TwoInteriorFixed (f : DiskDiffeomorphism) : Prop :=
  ∃ p q, radiusSq p < 1 ∧ radiusSq q < 1 ∧ p ≠ q ∧ f.toFun p = p ∧ f.toFun q = q

def DiskConjugate (f g : DiskDiffeomorphism) : Prop :=
  ∃ k : DiskDiffeomorphism, ∀ p ∈ disk, k.toFun (f.toFun p) = g.toFun (k.toFun p)

/-- The infimum in `{0,1}` of the indicator for two interior fixed points. -/
def fixedPointInvariant (allowed : DiskDiffeomorphism → Prop) (b : BraidClass) : ℝ := by
  classical
  exact if ∃ f, allowed f ∧ Represents f b ∧ ¬ TwoInteriorFixed f then 0 else 1

def HasAdditionalMonotoneInvariant (allowed : DiskDiffeomorphism → Prop) : Prop :=
  ∃ score : BraidClass → ℝ,
    (∀ f g, DiskConjugate f g → (TwoInteriorFixed f ↔ TwoInteriorFixed g)) ∧
    (∀ b, 0 ≤ score b) ∧
    (∀ b, score b = fixedPointInvariant allowed b) ∧
    (∀ b c, Forces allowed b c → score c ≤ score b) ∧
    ∃ f b c, allowed f ∧ Set.EqOn f.toFun id disk ∧
      Represents f b ∧ Represents f c ∧ score b < score c

theorem main : HasAdditionalMonotoneInvariant (fun _ => True) ∧
    HasAdditionalMonotoneInvariant AreaPreserving := by
  sorry

end

end OMA.S_mo_5140
