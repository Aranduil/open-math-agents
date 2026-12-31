import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Maps.Proper.Basic

/-!
# A sufficient condition for rigidity of families of polarized Calabi–Yau manifolds

Source: https://math.stackexchange.com/questions/2633765 (user61135, CC BY-SA 3.0)
Problem: https://lefttosolve.com/p/mse-2633765/
Credit: @HenryHe520

The question asks for sufficient hypotheses over a higher-dimensional compact
Kähler base. We take a smooth family whose classifying map f and all its disk
deformations take values in a smooth complex moduli space M. The proposed
condition is H⁰(B, f*TM) = 0. Rigidity means constancy in the disk direction
of the classifying map, with the base B fixed. The curve case in the question
is background.

For the classifying-map interpretation see Liu, Todorov, Yau and Zuo,
https://arxiv.org/abs/math/0308209, §§2.4 and 3. Here a polarized Calabi–Yau
is a compact connected Kähler manifold with trivial canonical bundle and a
positive holomorphic line bundle. See also https://arxiv.org/abs/1702.07886
for the trivial-canonical-bundle convention.
-/

namespace OMA.S_mse_2633765

open scoped Manifold ContDiff
open TopologicalSpace

noncomputable section

abbrev V (d : ℕ) := Fin d → ℂ

/-- A complex manifold of complex dimension d, without boundary. -/
structure CManifold (d : ℕ) where
  carrier : Type
  [top : TopologicalSpace carrier]
  [atlas : ChartedSpace (V d) carrier]
  [haus : T2Space carrier]
  [second : SecondCountableTopology carrier]
  [analytic : IsManifold 𝓘(ℂ, V d) ω carrier]

variable {a b d m n : ℕ}

instance cmTop (A : CManifold d) : TopologicalSpace A.carrier := A.top
instance cmAtlas (A : CManifold d) : ChartedSpace (V d) A.carrier := A.atlas
instance cmComplex (A : CManifold d) : IsManifold 𝓘(ℂ, V d) ω A.carrier := A.analytic
instance cmHaus (A : CManifold d) : T2Space A.carrier := A.haus
instance cmSecond (A : CManifold d) : SecondCountableTopology A.carrier := A.second

/-- A smooth strictly plurisubharmonic potential on an open set. The sum of
the real Hessians in directions v and iv is four times the Levi form on v. -/
def StrictPotential (A : CManifold d) (U : Set A.carrier) (φ : A.carrier → ℝ) : Prop :=
  ∀ x ∈ U,
    let e := chartAt (V d) x
    let u := φ ∘ e.symm
    let H := fderiv ℝ (fderiv ℝ u) (e x)
    ContDiffAt ℝ ∞ u (e x) ∧
      ∀ v : V d, v ≠ 0 → 0 < H v v + H (Complex.I • v) (Complex.I • v)

/-- Local Kähler potentials differ locally by real parts of holomorphic functions. -/
def IsKahler (A : CManifold d) : Prop :=
  ∃ (U : A.carrier → Set A.carrier) (φ : A.carrier → A.carrier → ℝ),
    (∀ i, IsOpen (U i) ∧ i ∈ U i ∧ StrictPotential A (U i) (φ i)) ∧
    ∀ i j, ∀ x ∈ U i ∩ U j, ∃ (W : Set A.carrier) (g : A.carrier → ℂ),
      IsOpen W ∧ x ∈ W ∧ W ⊆ U i ∩ U j ∧
      MDifferentiableOn 𝓘(ℂ, V d) 𝓘(ℂ) g W ∧
      ∀ y ∈ W, φ i y - φ j y = (g y).re

/-- Coefficients of a nowhere vanishing holomorphic top form in the chosen charts. -/
def TrivialCanonical (A : CManifold d) : Prop :=
  ∃ c : A.carrier → A.carrier → ℂ,
    (∀ i, MDifferentiableOn 𝓘(ℂ, V d) 𝓘(ℂ) (c i) (chartAt (V d) i).source ∧
      ∀ x ∈ (chartAt (V d) i).source, c i x ≠ 0) ∧
    ∀ i j,
      let e := chartAt (V d) i
      let h := chartAt (V d) j
      ∀ x ∈ e.source ∩ h.source,
        c i x = c j x * LinearMap.det (fderiv ℂ (h ∘ e.symm) (e x)).toLinearMap

/-- A manifold with local data for a line bundle. The coordinate convention
is zᵢ = gᵢⱼ zⱼ. All cocycle conditions are imposed by HasLineBundle. -/
structure Pair (d : ℕ) where
  space : CManifold d
  U : space.carrier → Set space.carrier
  g : space.carrier → space.carrier → space.carrier → ℂ

abbrev Pair.Pt (P : Pair d) := P.space.carrier

def HasLineBundle (P : Pair d) : Prop :=
  (∀ i, IsOpen (P.U i) ∧ i ∈ P.U i) ∧
  (∀ i j, MDifferentiableOn 𝓘(ℂ, V d) 𝓘(ℂ) (P.g i j) (P.U i ∩ P.U j) ∧
    ∀ x ∈ P.U i ∩ P.U j, P.g i j x ≠ 0) ∧
  ∀ i j k, ∀ x ∈ P.U i ∩ P.U j ∩ P.U k, P.g i j x * P.g j k x = P.g i k x

/-- A Hermitian metric of positive curvature, with squared norms exp(-φᵢ) in
the local frames. On a compact complex manifold this expresses ampleness. -/
def PositiveLine (P : Pair d) : Prop :=
  ∃ φ : P.Pt → P.Pt → ℝ,
    (∀ i, StrictPotential P.space (P.U i) (φ i)) ∧
    ∀ i j, ∀ x ∈ P.U i ∩ P.U j,
      Real.exp (-φ j x) = ‖P.g i j x‖ ^ 2 * Real.exp (-φ i x)

def PolarizedCY (P : Pair n) : Prop :=
  CompactSpace P.Pt ∧ ConnectedSpace P.Pt ∧ IsKahler P.space ∧
  TrivialCanonical P.space ∧ HasLineBundle P ∧ PositiveLine P

/-- A holomorphic embedding with an isomorphism of the source line bundle
to the pullback of the target bundle, in local frames on the common cover. -/
def PolarizedEmbedding (P : Pair a) (Q : Pair d) (e : P.Pt → Q.Pt) : Prop :=
  Topology.IsEmbedding e ∧ MDifferentiable 𝓘(ℂ, V a) 𝓘(ℂ, V d) e ∧
  (∀ x, Function.Injective (mfderiv 𝓘(ℂ, V a) 𝓘(ℂ, V d) e x)) ∧
  ∃ h : P.Pt → Q.Pt → P.Pt → ℂ,
    let W := fun i j => P.U i ∩ e ⁻¹' Q.U j
    (∀ i j, MDifferentiableOn 𝓘(ℂ, V a) 𝓘(ℂ) (h i j) (W i j) ∧
      ∀ x ∈ W i j, h i j x ≠ 0) ∧
    ∀ i j k l, ∀ x ∈ W i j ∩ W k l,
      h i j x * P.g i k x = Q.g j l (e x) * h k l x

/-- A projection to the parameter space together with line bundle data
on the total space. Positivity is required only on the fibres. -/
structure Family (S : Type) (d : ℕ) where
  total : Pair d
  proj : total.Pt → S

variable {S : Type}

/-- P presents the polarized fibre over s, including its induced complex structure. -/
def IsFibre (X : Family S d) (s : S) (P : Pair n) : Prop :=
  ∃ e : P.Pt → X.total.Pt, PolarizedEmbedding P X.total e ∧
    Set.range e = {x | X.proj x = s}

section Families

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] [TopologicalSpace S] [ChartedSpace H S]

/-- A proper surjective holomorphic submersion with polarized Calabi–Yau
fibres of complex dimension n. Surjectivity of the derivative is pointwise. -/
def IsCYFamily (I : ModelWithCorners ℂ E H) (n : ℕ) (X : Family S d) : Prop :=
  HasLineBundle X.total ∧ IsProperMap X.proj ∧ Function.Surjective X.proj ∧
  MDifferentiable 𝓘(ℂ, V d) I X.proj ∧
  (∀ x, Function.Surjective (mfderiv 𝓘(ℂ, V d) I X.proj x)) ∧
  ∀ s, ∃ P : Pair n, PolarizedCY P ∧ IsFibre X s P

/-- The map is holomorphic and selects the correct polarized isomorphism
class at every parameter. -/
def Classifies (I : ModelWithCorners ℂ E H) {M : CManifold m}
    (rep : M.carrier → Pair n) (X : Family S d) (f : S → M.carrier) : Prop :=
  MDifferentiable I 𝓘(ℂ, V m) f ∧ ∀ s, IsFibre X s (rep (f s))

end Families

/-- Choose representatives only for the moduli classes in M. Different
points must represent nonisomorphic polarized manifolds. No universal line
bundle on a coarse moduli space is assumed. -/
def ModuliRepresentatives {M : CManifold m} (rep : M.carrier → Pair n) : Prop :=
  (∀ p, PolarizedCY (rep p)) ∧
  ∀ p q, (∃ e : (rep p).Pt → (rep q).Pt,
    PolarizedEmbedding (rep p) (rep q) e ∧ Function.Surjective e) → p = q

abbrev disk : Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

def origin : ↥disk := ⟨(0 : ℂ), Metric.mem_ball_self zero_lt_one⟩

variable {B : CManifold b} {M : CManifold m}

/-- A family on B × Δ with the entire polarized family X identified with
the restriction over B × {0} by an embedding over the identity on B. -/
def DiskDeformation (X : Family B.carrier (b + n))
    (Y : Family (B.carrier × ↥disk) (b + 1 + n)) : Prop :=
  IsCYFamily (𝓘(ℂ, V b).prod 𝓘(ℂ)) n Y ∧
  ∃ e : X.total.Pt → Y.total.Pt, PolarizedEmbedding X.total Y.total e ∧
    (∀ x, Y.proj (e x) = (X.proj x, origin)) ∧
    Set.range e = {y | (Y.proj y).2 = origin}

/-- A joint holomorphic classifying map for the deformation with prescribed
central classifying map f. -/
def ClassifiesDisk (rep : M.carrier → Pair n) (f : B.carrier → M.carrier)
    (Y : Family (B.carrier × ↥disk) (b + 1 + n))
    (F : B.carrier × ↥disk → M.carrier) : Prop :=
  Classifies (𝓘(ℂ, V b).prod 𝓘(ℂ)) rep Y F ∧ ∀ x, F (x, origin) = f x

/-- H⁰(B, f*TM) = 0. A section along f is holomorphic when its lift to the
total tangent bundle is holomorphic. -/
def NoHolomorphicSections (f : B.carrier → M.carrier) : Prop :=
  ∀ v : (x : B.carrier) → TangentSpace 𝓘(ℂ, V m) (f x),
    MDifferentiable 𝓘(ℂ, V b) (𝓘(ℂ, V m).prod 𝓘(ℂ, V m))
      (fun x => (⟨f x, v x⟩ : TangentBundle 𝓘(ℂ, V m) M.carrier)) →
    ∀ x, v x = 0

/-- Every polarized deformation over the fixed base has constant moduli
in the parameter direction. The function f may vary with x. -/
def RigidOverBase (X : Family B.carrier (b + n)) (rep : M.carrier → Pair n)
    (f : B.carrier → M.carrier) : Prop :=
  ∀ Y : Family (B.carrier × ↥disk) (b + 1 + n), DiskDeformation X Y →
    ∀ F : B.carrier × ↥disk → M.carrier, ClassifiesDisk rep f Y F →
      ∀ (x : B.carrier) (t : ↥disk), F (x, t) = f x

theorem main :
    ∀ (b n m : ℕ) (B : CManifold b) (M : CManifold m)
      (X : Family B.carrier (b + n)) (rep : M.carrier → Pair n)
      (f : B.carrier → M.carrier),
      1 < b → CompactSpace B.carrier → IsKahler B →
      IsCYFamily 𝓘(ℂ, V b) n X → ModuliRepresentatives rep →
      Classifies 𝓘(ℂ, V b) rep X f →
      (∀ Y : Family (B.carrier × ↥disk) (b + 1 + n),
        DiskDeformation X Y → ∃ F, ClassifiesDisk rep f Y F) →
      NoHolomorphicSections f → RigidOverBase X rep f := by
  sorry

end

end OMA.S_mse_2633765
