import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homotopy.Basic

/-!
# Strengthening the Compression Lemma in homotopy theory

Source: https://mathoverflow.net/questions/122305 (Mark Grant, CC BY-SA 3.0)
Credit: @HenryHe520

The question asks for additional hypotheses on a map of pairs or its data.
The proposed hypothesis here concerns the source pair. Each positive-dimensional
cell outside A has an attaching map homotopic into A within the preceding
relative skeleton. No vanishing of the relative homotopy groups of (Y, B)
themselves is required.

For relative homotopy use the based disk model of Hatcher, Algebraic Topology,
§4.1, p. 343, and the component convention in Lemma 4.6, pp. 346–347.
https://pi.math.cornell.edu/~hatcher/AT/ATch4.pdf
-/

namespace OMA.S_mo_122305

open Set Topology
open scoped unitInterval

/-- Mathlib uses the sup norm on the domain of a characteristic map. -/
abbrev Disk (n : ℕ) := ↥(Metric.closedBall (0 : Fin n → ℝ) 1)

def boundary (n : ℕ) : Set (Disk n) :=
  {z | z.val ∈ Metric.sphere (0 : Fin n → ℝ) 1}

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- In positive degrees, every based relative disk represents the distinguished
class after composition with f. During the homotopy its marked point stays
fixed and its boundary stays in B. This also covers the pointed set in degree one.
In degree zero, the path component of every image point must meet B. -/
def InducesZero (A : Set X) (B : Set Y) (f : C(X, Y)) (n : ℕ) : Prop :=
  if n = 0 then
    ∀ x : X, ∃ b ∈ B, Joined (f x) b
  else
    ∀ a ∈ A, ∀ p ∈ boundary n, ∀ u : C(Disk n, X),
      MapsTo u (boundary n) A → u p = a →
        (f.comp u).HomotopicWith (ContinuousMap.const (Disk n) (f a))
          (fun v => MapsTo v (boundary n) B ∧ v p = f a)

variable [T2Space X] [CWComplex (univ : Set X)]

/-- Only dimensions of cells outside the subcomplex A are tested. -/
def HasRelativeCell (A : CWComplex.Subcomplex (univ : Set X)) (n : ℕ) : Prop :=
  ∃ e : RelCWComplex.cell (univ : Set X) n, e ∉ A.I n

/-- For each relative n-cell with n positive, deform its attaching map into A
through maps taking values in the union of A and the cells of dimension below n. -/
def AttachmentsDeformInto (A : CWComplex.Subcomplex (univ : Set X)) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ e : RelCWComplex.cell (univ : Set X) n, e ∉ A.I n →
    ∃ H : C(I × ↥(Metric.sphere (0 : Fin n → ℝ) 1), X),
      (∀ z, H (0, z) = RelCWComplex.map (C := (univ : Set X)) n e z.val) ∧
      (∀ t z, H (t, z) ∈ A.carrier ∪ (CWComplex.skeletonLT (univ : Set X) n).carrier) ∧
      ∀ z, H (1, z) ∈ A.carrier

theorem main :
    ∀ (A : CWComplex.Subcomplex (univ : Set X)) (B : Set Y) (f : C(X, Y)),
      A.carrier.Nonempty → MapsTo f A.carrier B →
      (∀ n, HasRelativeCell A n → InducesZero A.carrier B f n) →
      AttachmentsDeformInto A →
      ∃ g : C(X, Y), MapsTo g univ B ∧ f.HomotopicRel g A.carrier := by
  sorry

end OMA.S_mo_122305
