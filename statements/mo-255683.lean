import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# MathOverflow 255683: Do the contragredient and twisted Jacquet functors commute?

Source: https://mathoverflow.net/questions/255683

Let `G` be a connected reductive linear algebraic group over a non-archimedean local field `F`,
let `U ⊂ G` be a connected unipotent algebraic subgroup with a nontrivial smooth character
`ψ : U(F) → ℂˣ`, and let `M ⊂ N_G(U)` be the identity connected component of the stabilizer of
`ψ`. For an irreducible smooth (and admissible) complex representation `(π, V)` of `G(F)`, let
`V_{U, ψ}` denote its twisted Jacquet module, `(π^∨, V^∨)` its smooth dual (contragredient), and
`ψ^∨(u) = ψ(u⁻¹)`. The question asks whether `(V_{U, ψ})^∨` and `(V^∨)_{U, ψ^∨}` are isomorphic
as representations of `M(F)`.
-/

namespace OMA.S_mo_255683

/-- A non-archimedean local field: a non-discrete, locally compact, totally disconnected,
Hausdorff topological field. -/
def IsNonArchimedeanLocalField (F : Type) [Field F] [TopologicalSpace F] : Prop :=
  IsTopologicalDivisionRing F ∧
    T2Space F ∧
    LocallyCompactSpace F ∧
    TotallyDisconnectedSpace F ∧
    ¬ DiscreteTopology F

/-- Coordinate-ring variable index for closed subgroups of `GL_n`: the `n × n` matrix entries
together with an inverse-determinant variable. -/
abbrev MatrixCoordIdx (n : ℕ) : Type :=
  (Fin n × Fin n) ⊕ Unit

/-- The generic `n × n` matrix of coordinate variables over `F`. -/
noncomputable def genericMatrix (F : Type) [CommRing F] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (MatrixCoordIdx n) F) :=
  fun i j => MvPolynomial.X (Sum.inl (i, j))

/-- Evaluation of coordinate polynomials on an element of `GL_n(E)` for a field extension `E/F`. -/
noncomputable def evalOnGL {F : Type} [Field F] {n : ℕ}
    (E : Type) [Field E] [Algebra F E] (g : Matrix.GeneralLinearGroup (Fin n) E) :
    MvPolynomial (MatrixCoordIdx n) F →+* E :=
  MvPolynomial.eval₂Hom (algebraMap F E)
    (Sum.elim (fun ij : Fin n × Fin n => g.1 ij.1 ij.2) (fun _ : Unit => (Matrix.det g.1)⁻¹))

/-- A Zariski-closed linear algebraic subgroup of `GL_n` defined over a field `F`. -/
structure LinearAlgSubgroup (F : Type) [Field F] (n : ℕ) where
  ideal : Ideal (MvPolynomial (MatrixCoordIdx n) F)
  det_inv_mem : Matrix.det (genericMatrix F n) * MvPolynomial.X (Sum.inr ()) - 1 ∈ ideal
  one_mem : ∀ (E : Type) [Field E] [Algebra F E], ∀ p ∈ ideal, evalOnGL E 1 p = 0
  mul_mem :
    ∀ (E : Type) [Field E] [Algebra F E] (g h : Matrix.GeneralLinearGroup (Fin n) E),
      (∀ p ∈ ideal, evalOnGL E g p = 0) →
      (∀ p ∈ ideal, evalOnGL E h p = 0) →
      ∀ p ∈ ideal, evalOnGL E (g * h) p = 0
  inv_mem :
    ∀ (E : Type) [Field E] [Algebra F E] (g : Matrix.GeneralLinearGroup (Fin n) E),
      (∀ p ∈ ideal, evalOnGL E g p = 0) →
      ∀ p ∈ ideal, evalOnGL E g⁻¹ p = 0

/-- The subgroup `G(E) ≤ GL_n(E)` of `E`-rational points of `G`. -/
def LinearAlgSubgroup.pts {F : Type} [Field F] {n : ℕ}
    (G : LinearAlgSubgroup F n) (E : Type) [Field E] [Algebra F E] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) E) where
  carrier := {g | ∀ p ∈ G.ideal, evalOnGL E g p = 0}
  one_mem' := G.one_mem E
  mul_mem' := G.mul_mem E _ _
  inv_mem' := G.inv_mem E _

/-- The base-changed coordinate ring `E[G]` for a field extension `E/F`. -/
abbrev LinearAlgSubgroup.CoordRing {F : Type} [Field F] {n : ℕ}
    (G : LinearAlgSubgroup F n) (E : Type) [Field E] [Algebra F E] : Type :=
  MvPolynomial (MatrixCoordIdx n) E ⧸
    Ideal.map (MvPolynomial.map (algebraMap F E)) G.ideal

/-- Closed subgroup inclusion `H ⊆ G` over `F`. -/
def LinearAlgSubgroup.IsClosedSubgroupOf {F : Type} [Field F] {n : ℕ}
    (H G : LinearAlgSubgroup F n) : Prop :=
  G.ideal ≤ H.ideal

/-- Smoothness and geometric connectedness of `G`: `K[G]` is an integral domain for every
algebraically closed field extension `K/F`. -/
def LinearAlgSubgroup.IsConnected {F : Type} [Field F] {n : ℕ}
    (G : LinearAlgSubgroup F n) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra F K], IsDomain (G.CoordRing K)

/-- Unipotence of `U`: every geometric point is a unipotent matrix. -/
def LinearAlgSubgroup.IsUnipotent {F : Type} [Field F] {n : ℕ}
    (U : LinearAlgSubgroup F n) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra F K]
    (u : Matrix.GeneralLinearGroup (Fin n) K), u ∈ U.pts K → (u.1 - 1) ^ n = 0

/-- Connected reductivity of `G`: `G` is smooth and geometrically connected, and over every
algebraically closed extension `K/F` has trivial geometric unipotent radical (no nontrivial
smooth connected normal unipotent closed subgroup). -/
def LinearAlgSubgroup.IsConnectedReductive {F : Type} [Field F] {n : ℕ}
    (G : LinearAlgSubgroup F n) : Prop :=
  G.IsConnected ∧
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra F K] (N : LinearAlgSubgroup K n),
      N.IsConnected →
      N.IsUnipotent →
      N.pts K ≤ G.pts K →
      (∀ g ∈ G.pts K, ∀ u ∈ N.pts K, g * u * g⁻¹ ∈ N.pts K) →
      N.pts K = ⊥

/-- The normalizer `N_{G(F)}(U(F))` inside `G(F)`. -/
def normalizerSet {F : Type} [Field F] {n : ℕ}
    (G U : Subgroup (Matrix.GeneralLinearGroup (Fin n) F)) :
    Set (Matrix.GeneralLinearGroup (Fin n) F) :=
  {g | g ∈ G ∧ ∀ u : Matrix.GeneralLinearGroup (Fin n) F,
    u ∈ U → g * u * g⁻¹ ∈ U ∧ g⁻¹ * u * g ∈ U}

/-- The stabilizer in `N_{G(F)}(U(F))` of a character `ψ : U(F) → ℂˣ`. -/
def charStabilizerSet {F : Type} [Field F] {n : ℕ}
    (G U : Subgroup (Matrix.GeneralLinearGroup (Fin n) F)) (ψ : U →* ℂˣ) :
    Set (Matrix.GeneralLinearGroup (Fin n) F) :=
  {g | g ∈ normalizerSet G U ∧
    ∀ (u : U) (hu : g * u.1 * g⁻¹ ∈ U), ψ ⟨g * u.1 * g⁻¹, hu⟩ = ψ u}

/-- `M ⊂ N_G(U)` is the identity connected component of the stabilizer of `ψ`: a smooth
geometrically connected closed `F`-subgroup of `G` whose `F`-points form an open finite-index
subgroup of `Stab_{N_{G(F)}(U(F))}(ψ)`. -/
def IsConnectedCharStabilizer {F : Type} [Field F] [TopologicalSpace F] {n : ℕ}
    (G U M : LinearAlgSubgroup F n) (ψ : U.pts F →* ℂˣ) : Prop :=
  M.IsClosedSubgroupOf G ∧
    M.IsConnected ∧
    (∀ g, g ∈ M.pts F → g ∈ charStabilizerSet (G.pts F) (U.pts F) ψ) ∧
    IsOpen {s : charStabilizerSet (G.pts F) (U.pts F) ψ | s.1 ∈ M.pts F} ∧
    ∃ T : Finset (Matrix.GeneralLinearGroup (Fin n) F),
      (∀ t ∈ T, t ∈ charStabilizerSet (G.pts F) (U.pts F) ψ) ∧
      ∀ s ∈ charStabilizerSet (G.pts F) (U.pts F) ψ, ∃ t ∈ T, ∃ m ∈ M.pts F, s = t * m

/-- A nontrivial smooth (locally constant, continuous) character `ψ : H → ℂˣ`. -/
def IsSmoothNontrivialChar {H : Type} [Group H] [TopologicalSpace H] (ψ : H →* ℂˣ) : Prop :=
  Continuous ψ ∧ IsOpen (ψ.ker : Set H) ∧ ∃ u : H, ψ u ≠ 1

/-- The inverse character `ψ^∨(u) = ψ(u⁻¹)`. -/
def invChar {H : Type} [Group H] (ψ : H →* ℂˣ) : H →* ℂˣ :=
  invMonoidHom.comp ψ

/-- Subspace `V^K` of vectors fixed by a subgroup `K ≤ H`. -/
def fixedSubmodule {H : Type} [Group H] {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ H V) (K : Subgroup H) : Submodule ℂ V :=
  ⨅ k ∈ K, LinearMap.ker (π k - LinearMap.id)

/-- Smoothness of a representation `(π, V)`: every vector has open stabilizer in `H`. -/
def IsSmoothRep {H : Type} [Group H] [TopologicalSpace H]
    {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ H V) : Prop :=
  ∀ v : V, IsOpen {h : H | π h v = v}

/-- Irreducibility of a complex representation `(π, V)`. -/
def IsIrreducibleRep {H : Type} [Group H]
    {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ H V) : Prop :=
  Nontrivial V ∧
    ∀ W : Submodule ℂ V, (∀ h : H, ∀ w ∈ W, π h w ∈ W) → W = ⊥ ∨ W = ⊤

/-- Admissibility of a smooth complex representation `(π, V)`: `V^K` is finite-dimensional over
`ℂ` for every open subgroup `K ≤ H`. -/
def IsAdmissibleRep {H : Type} [Group H] [TopologicalSpace H]
    {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ H V) : Prop :=
  IsSmoothRep π ∧ ∀ K : Subgroup H, IsOpen (K : Set H) → Module.Finite ℂ (fixedSubmodule π K)

/-- Submodule of smooth vectors of a representation `(π, V)`, spanned by `V^K` as `K` ranges over
all open subgroups of `H`. -/
def smoothSubmodule {H : Type} [Group H] [TopologicalSpace H]
    {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ H V) : Submodule ℂ V :=
  ⨆ (K : Subgroup H) (_ : IsOpen (K : Set H)), fixedSubmodule π K

/-- Underlying complex vector space `V^∨` of the smooth dual (contragredient) of `(π, V)`. -/
abbrev SmoothDual {H : Type} [Group H] [TopologicalSpace H]
    {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ H V) : Type :=
  ↥(smoothSubmodule π.dual)

/-- `πDual` is the contragredient action `(π^∨(h) φ)(v) = φ(π(h⁻¹) v)` on `V^∨`. -/
def IsContragredientRep {H : Type} [Group H] [TopologicalSpace H]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ H V) (πDual : Representation ℂ H (SmoothDual π)) : Prop :=
  ∀ (h : H) (φ : SmoothDual π) (v : V), (πDual h φ).1 v = φ.1 (π h⁻¹ v)

/-- Subspace `V(U, ψ)` spanned by `π(u) v - ψ(u) v` for `u ∈ U` and `v ∈ V`. -/
noncomputable def twistedJacquetKernel {A : Type} [Group A] {G : Subgroup A}
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (U : Subgroup A) (ψ : U →* ℂˣ) : Submodule ℂ V :=
  Submodule.span ℂ
    {w : V | ∃ (u : U) (hu : u.1 ∈ G) (v : V), w = π ⟨u.1, hu⟩ v - ((ψ u : ℂˣ) : ℂ) • v}

/-- Underlying complex vector space `V_{U, ψ} = V / V(U, ψ)` of the twisted Jacquet module. -/
abbrev TwistedJacquet {A : Type} [Group A] {G : Subgroup A}
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (U : Subgroup A) (ψ : U →* ℂˣ) : Type :=
  V ⧸ twistedJacquetKernel π U ψ

/-- `ρ` is the induced action of `M` on the twisted Jacquet module `V_{U, ψ}`. -/
def IsTwistedJacquetRep {A : Type} [Group A] {G M : Subgroup A}
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (U : Subgroup A) (ψ : U →* ℂˣ)
    (ρ : Representation ℂ M (TwistedJacquet π U ψ)) : Prop :=
  ∀ (m : M) (hm : m.1 ∈ G) (v : V),
    ρ m (Submodule.mkQ (twistedJacquetKernel π U ψ) v) =
      Submodule.mkQ (twistedJacquetKernel π U ψ) (π ⟨m.1, hm⟩ v)

/-- Isomorphism of complex representations of a group `H`. -/
def AreIsomorphicReps {H : Type} [Group H]
    {W₁ W₂ : Type} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    (ρ₁ : Representation ℂ H W₁) (ρ₂ : Representation ℂ H W₂) : Prop :=
  ∃ e : W₁ ≃ₗ[ℂ] W₂, ∀ (h : H) (w : W₁), e (ρ₁ h w) = ρ₂ h (e w)

/-- Do the contragredient and twisted Jacquet functors commute, i.e., are `(V_{U, ψ})^∨` and
`(V^∨)_{U, ψ^∨}` isomorphic as `M(F)`-representations for every irreducible smooth admissible
complex representation `(π, V)` of a connected reductive group `G` over a non-archimedean local
field `F`, connected unipotent subgroup `U ⊂ G`, and nontrivial smooth character `ψ : U(F) → ℂˣ`
with connected stabilizer `M ⊂ N_G(U)`? -/
theorem main :
    ∀ (F : Type) [Field F] [TopologicalSpace F],
      IsNonArchimedeanLocalField F →
      ∀ (n : ℕ) (G U M : LinearAlgSubgroup F n),
        G.IsConnectedReductive →
        U.IsClosedSubgroupOf G →
        U.IsConnected →
        U.IsUnipotent →
        ∀ (ψ : U.pts F →* ℂˣ),
          IsSmoothNontrivialChar ψ →
          IsConnectedCharStabilizer G U M ψ →
          ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
            (π : Representation ℂ (G.pts F) V),
            IsIrreducibleRep π →
            IsAdmissibleRep π →
            ∀ (πDual : Representation ℂ (G.pts F) (SmoothDual π)),
              IsContragredientRep π πDual →
              ∀ (πJac : Representation ℂ (M.pts F) (TwistedJacquet π (U.pts F) ψ)),
                IsTwistedJacquetRep π (U.pts F) ψ πJac →
                ∀ (lhs : Representation ℂ (M.pts F) (SmoothDual πJac)),
                  IsContragredientRep πJac lhs →
                  ∀ (rhs : Representation ℂ (M.pts F)
                      (TwistedJacquet πDual (U.pts F) (invChar ψ))),
                    IsTwistedJacquetRep πDual (U.pts F) (invChar ψ) rhs →
                    AreIsomorphicReps lhs rhs := by
  sorry

end OMA.S_mo_255683
