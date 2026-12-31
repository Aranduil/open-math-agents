import Mathlib

/-!
# MathOverflow 335090: Are vertex operator algebras ever conspiratorial?

Source: https://mathoverflow.net/questions/335090 (posed by Theo Johnson-Freyd)

Let `V` be a simple, unitary, rational, CFT-type vertex operator algebra over `ℂ`, and let
`𝔤 = V₁` be its Lie algebra of spin-`1` fields acting on each weight space `Vₙ` via the zero mode
`a ↦ a₍₀₎`. Suppose that for nonnegative integer spins `r, s, t` and mode index `m = r + s - t - 1`,
the OPE component `f : Vᵣ ⊗ Vₛ → Vₜ` given by `u ⊗ v ↦ u₍ₘ₎ v` is nonzero, `Vᵣ` and `Vₛ` are simple
`𝔤`-modules, `Vₜ = ⨁ᵢ Mᵢ` decomposes into pairwise non-isomorphic simple `𝔤`-modules (all of
multiplicity `1`), and `I = Mᵢ₀` is a simple summand for which `Hom_𝔤(Vᵣ ⊗ Vₛ, I)` is
one-dimensional (and compatible with Borcherds (skew-)symmetry when `r = s`).

The question asks whether `V` can conspire to make the `I`-component `f_I : Vᵣ ⊗ Vₛ → I` vanish.
-/

namespace OMA.S_mo_335090

/-- Generalized binomial coefficient `m(m - 1)⋯(m - j + 1) / j!` in `ℂ` for `m : ℤ` and `j : ℕ`. -/
noncomputable def cBinom (m : ℤ) (j : ℕ) : ℂ :=
  (∏ i ∈ Finset.range j, ((m : ℂ) - (i : ℂ))) / (j.factorial : ℂ)

/-- A vertex operator algebra over `ℂ` (Frenkel–Lepowsky–Meurman / Kac). -/
structure VertexOperatorAlgebra (V : Type) [AddCommGroup V] [Module ℂ V] where
  wtSpace : ℤ → Submodule ℂ V
  wtSpace_internal : DirectSum.IsInternal wtSpace
  wtSpace_finite : ∀ n : ℤ, Module.Finite ℂ (wtSpace n)
  wtSpace_bddBelow : ∃ N : ℤ, ∀ n : ℤ, n < N → wtSpace n = ⊥
  vac : V
  vac_ne_zero : vac ≠ 0
  vac_mem : vac ∈ wtSpace 0
  omega : V
  omega_mem : omega ∈ wtSpace 2
  centralCharge : ℂ
  mode : V →ₗ[ℂ] ℤ → (V →ₗ[ℂ] V)
  mode_mem : ∀ r s m : ℤ, ∀ u ∈ wtSpace r, ∀ v ∈ wtSpace s,
    mode u m v ∈ wtSpace (r + s - m - 1)
  lower_truncation : ∀ u v : V, ∃ N : ℤ, ∀ n : ℤ, N ≤ n → mode u n v = 0
  vacuum_mode : ∀ n : ℤ, mode vac n = if n = -1 then LinearMap.id else 0
  creation_neg_one : ∀ u : V, mode u (-1) vac = u
  creation_nonneg : ∀ u : V, ∀ n : ℤ, 0 ≤ n → mode u n vac = 0
  borcherds : ∀ (u v w : V) (p q r : ℤ),
    (∑ᶠ j : ℕ, ((-1 : ℂ) ^ j * cBinom q j) •
      (mode u (p + q - (j : ℤ)) (mode v (r + (j : ℤ)) w) -
        (-1 : ℂ) ^ q • mode v (q + r - (j : ℤ)) (mode u (p + (j : ℤ)) w))) =
    ∑ᶠ j : ℕ, cBinom p j • mode (mode u (q + (j : ℤ)) v) (p + r - (j : ℤ)) w
  virasoro : ∀ m n : ℤ,
    mode omega (m + 1) ∘ₗ mode omega (n + 1) - mode omega (n + 1) ∘ₗ mode omega (m + 1) =
      ((m : ℂ) - (n : ℂ)) • mode omega (m + n + 1) +
        (if m + n = 0 then (centralCharge * ((m : ℂ) ^ 3 - (m : ℂ)) / 12) • LinearMap.id else 0)
  grading : ∀ n : ℤ, ∀ v ∈ wtSpace n, mode omega 1 v = (n : ℂ) • v
  translation : ∀ (u : V) (n : ℤ), mode (mode omega 0 u) n = -(n : ℂ) • mode u (n - 1)

/-- Virasoro mode `Lₙ = ω₍ₙ₊₁₎`. -/
def VertexOperatorAlgebra.vir {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : VertexOperatorAlgebra V) (n : ℤ) : Module.End ℂ V :=
  A.mode A.omega (n + 1)

/-- A VOA is of CFT type if `Vₙ = 0` for all `n < 0` and `V₀ = ℂ · 𝟏`. -/
def IsCFTType {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : VertexOperatorAlgebra V) : Prop :=
  (∀ n : ℤ, n < 0 → A.wtSpace n = ⊥) ∧ A.wtSpace 0 = Submodule.span ℂ {A.vac}

/-- A VOA is simple if it has no proper nonzero two-sided VOA ideals. -/
def IsSimpleVOA {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : VertexOperatorAlgebra V) : Prop :=
  ∀ J : Submodule ℂ V,
    (∀ (u : V) (n : ℤ), ∀ v ∈ J, A.mode u n v ∈ J) →
    (∀ u ∈ J, ∀ (n : ℤ) (v : V), A.mode u n v ∈ J) →
    J = ⊥ ∨ J = ⊤

/-- A VOA is unitary if it admits an antilinear VOA involution `φ` and a positive-definite
invariant Hermitian form (Dong–Lin). -/
def IsUnitary {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : VertexOperatorAlgebra V) : Prop :=
  ∃ (phi : V →ₛₗ[starRingEnd ℂ] V) (inner : V → V → ℂ),
    (∀ v : V, phi (phi v) = v) ∧
    phi A.vac = A.vac ∧
    phi A.omega = A.omega ∧
    (∀ (u : V) (n : ℤ) (v : V), phi (A.mode u n v) = A.mode (phi u) n (phi v)) ∧
    (∀ u v₁ v₂ : V, inner u (v₁ + v₂) = inner u v₁ + inner u v₂) ∧
    (∀ (u : V) (c : ℂ) (v : V), inner u (c • v) = c * inner u v) ∧
    (∀ u v : V, inner u v = starRingEnd ℂ (inner v u)) ∧
    (∀ v : V, 0 ≤ (inner v v).re) ∧
    (∀ v : V, inner v v = 0 → v = 0) ∧
    ∀ (r : ℕ), ∀ u ∈ A.wtSpace (r : ℤ), ∀ (v w : V) (n : ℤ),
      inner v (A.mode u n w) =
        ∑ j ∈ Finset.range (r + 1),
          ((-1 : ℂ) ^ r / (j.factorial : ℂ)) *
            inner (A.mode ((A.vir 1 ^ j) (phi u)) (2 * (r : ℤ) - n - (j : ℤ) - 2) v) w

/-- An admissible (`ℕ`-graded) weak module over a VOA `A` (Dong–Li–Mason). -/
structure AdmissibleModule {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : VertexOperatorAlgebra V) (M : Type) [AddCommGroup M] [Module ℂ M] where
  grade : ℕ → Submodule ℂ M
  grade_internal : DirectSum.IsInternal grade
  modeM : V →ₗ[ℂ] ℤ → (M →ₗ[ℂ] M)
  lower_truncation : ∀ (u : V) (w : M), ∃ N : ℤ, ∀ n : ℤ, N ≤ n → modeM u n w = 0
  vacuum_mode : ∀ n : ℤ, modeM A.vac n = if n = -1 then LinearMap.id else 0
  borcherds : ∀ (u v : V) (w : M) (p q r : ℤ),
    (∑ᶠ j : ℕ, ((-1 : ℂ) ^ j * cBinom q j) •
      (modeM u (p + q - (j : ℤ)) (modeM v (r + (j : ℤ)) w) -
        (-1 : ℂ) ^ q • modeM v (q + r - (j : ℤ)) (modeM u (p + (j : ℤ)) w))) =
    ∑ᶠ j : ℕ, cBinom p j • modeM (A.mode u (q + (j : ℤ)) v) (p + r - (j : ℤ)) w
  modeM_mem : ∀ (r : ℤ), ∀ u ∈ A.wtSpace r, ∀ (m : ℤ) (k : ℕ), ∀ w ∈ grade k,
    if (k : ℤ) + r - m - 1 < 0 then modeM u m w = 0
    else modeM u m w ∈ grade ((k : ℤ) + r - m - 1).toNat

/-- A VOA is rational if every admissible module is completely reducible (Dong–Li–Mason). -/
def IsRationalVOA {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : VertexOperatorAlgebra V) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (P : AdmissibleModule A M) (N : Submodule ℂ M),
    (∀ (u : V) (n : ℤ), ∀ w ∈ N, P.modeM u n w ∈ N) →
    ∃ N' : Submodule ℂ M, (∀ (u : V) (n : ℤ), ∀ w ∈ N', P.modeM u n w ∈ N') ∧ IsCompl N N'

/-- A subspace `W ≤ V` is invariant under the zero-mode action of `𝔤 = V₁`. -/
def IsGSubmodule {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : VertexOperatorAlgebra V) (W : Submodule ℂ V) : Prop :=
  ∀ a ∈ A.wtSpace 1, ∀ w ∈ W, A.mode a 0 w ∈ W

/-- A nonzero `𝔤`-submodule with no proper nonzero `𝔤`-submodules. -/
def IsSimpleGSubmodule {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : VertexOperatorAlgebra V) (W : Submodule ℂ V) : Prop :=
  W ≠ ⊥ ∧ IsGSubmodule A W ∧
    ∀ U : Submodule ℂ V, U ≤ W → IsGSubmodule A U → U = ⊥ ∨ U = W

/-- A `ℂ`-linear map between `𝔤`-invariant subspaces intertwining `𝔤 = V₁`. -/
def IsGLinear {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : VertexOperatorAlgebra V) {U W : Submodule ℂ V} (φ : U →ₗ[ℂ] W) : Prop :=
  ∀ a ∈ A.wtSpace 1, ∀ (u : U) (hu : A.mode a 0 u.1 ∈ U),
    (φ ⟨A.mode a 0 u.1, hu⟩).1 = A.mode a 0 (φ u).1

/-- Two `𝔤`-submodules are isomorphic as `𝔤`-modules. -/
def AreGIso {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : VertexOperatorAlgebra V) (U W : Submodule ℂ V) : Prop :=
  ∃ e : U ≃ₗ[ℂ] W, IsGLinear A e.toLinearMap

/-- `W` decomposes as an internal direct sum of pairwise non-isomorphic simple `𝔤`-submodules. -/
def IsMultiplicityFreeDecomp {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : VertexOperatorAlgebra V) (W : Submodule ℂ V) {ι : Type}
    (M : ι → Submodule ℂ V) : Prop :=
  (∀ i : ι, M i ≤ W ∧ IsSimpleGSubmodule A (M i)) ∧
    (⨆ i : ι, M i) = W ∧ iSupIndep M ∧
    ∀ i j : ι, i ≠ j → ¬ AreGIso A (M i) (M j)

/-- A `ℂ`-bilinear map `U₁ × U₂ → W` corresponding to a `𝔤`-invariant map `U₁ ⊗ U₂ → W`. -/
def IsGBilinear {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : VertexOperatorAlgebra V) {U₁ U₂ W : Submodule ℂ V}
    (β : U₁ →ₗ[ℂ] U₂ →ₗ[ℂ] W) : Prop :=
  ∀ a ∈ A.wtSpace 1, ∀ (u₁ : U₁) (hu₁ : A.mode a 0 u₁.1 ∈ U₁)
    (u₂ : U₂) (hu₂ : A.mode a 0 u₂.1 ∈ U₂),
    (β ⟨A.mode a 0 u₁.1, hu₁⟩ u₂).1 + (β u₁ ⟨A.mode a 0 u₂.1, hu₂⟩).1 =
      A.mode a 0 (β u₁ u₂).1

/-- The space of `𝔤`-invariant maps `U₁ ⊗ U₂ → W` is one-dimensional over `ℂ`. -/
def HasOneDimGInvMaps {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : VertexOperatorAlgebra V) (U₁ U₂ W : Submodule ℂ V) : Prop :=
  ∃ β₀ : U₁ →ₗ[ℂ] U₂ →ₗ[ℂ] W,
    β₀ ≠ 0 ∧ IsGBilinear A β₀ ∧
    ∀ β : U₁ →ₗ[ℂ] U₂ →ₗ[ℂ] W, IsGBilinear A β → ∃ c : ℂ, β = c • β₀

/-- When `r = s`, `𝔤`-invariant maps `Vᵣ ⊗ Vᵣ → I` match the Borcherds (skew-)symmetry parity
`(-1)^(m + 1 + k)` at the `L₋₁`-depth `k` of `I` in `Vₜ`. -/
def SymmetryCompatible {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : VertexOperatorAlgebra V) (r t : ℕ) (m : ℤ) (I : Submodule ℂ V) : Prop :=
  ∃ k : ℕ,
    I ≤ Submodule.map (A.vir (-1) ^ k) (A.wtSpace ((t : ℤ) - (k : ℤ))) ∧
    ¬ I ≤ Submodule.map (A.vir (-1) ^ (k + 1)) (A.wtSpace ((t : ℤ) - ((k : ℤ) + 1))) ∧
    ∀ β : A.wtSpace (r : ℤ) →ₗ[ℂ] A.wtSpace (r : ℤ) →ₗ[ℂ] I,
      IsGBilinear A β →
        ∀ u v : A.wtSpace (r : ℤ), β v u = (-1 : ℂ) ^ (m + 1 + (k : ℤ)) • β u v

/-- Can a simple, unitary, rational, CFT-type VOA have a nonzero OPE component `f : Vᵣ ⊗ Vₛ → Vₜ`
with `Vᵣ, Vₛ` simple `𝔤`-modules, `Vₜ` multiplicity-free, and a simple summand `I ⊆ Vₜ` with
`dim Hom_𝔤(Vᵣ ⊗ Vₛ, I) = 1` (and matching symmetry when `r = s`) such that `f_I = 0`? -/
theorem main :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (A : VertexOperatorAlgebra V),
      IsCFTType A ∧ IsSimpleVOA A ∧ IsUnitary A ∧ IsRationalVOA A ∧
      ∃ (r s t : ℕ) (m : ℤ),
        (r : ℤ) + (s : ℤ) - m - 1 = (t : ℤ) ∧
        (∃ u ∈ A.wtSpace (r : ℤ), ∃ v ∈ A.wtSpace (s : ℤ), A.mode u m v ≠ 0) ∧
        IsSimpleGSubmodule A (A.wtSpace (r : ℤ)) ∧
        IsSimpleGSubmodule A (A.wtSpace (s : ℤ)) ∧
        ∃ (ι : Type) (M : ι → Submodule ℂ V) (i₀ : ι),
          IsMultiplicityFreeDecomp A (A.wtSpace (t : ℤ)) M ∧
          HasOneDimGInvMaps A (A.wtSpace (r : ℤ)) (A.wtSpace (s : ℤ)) (M i₀) ∧
          (r = s → SymmetryCompatible A r t m (M i₀)) ∧
          ∀ u ∈ A.wtSpace (r : ℤ), ∀ v ∈ A.wtSpace (s : ℤ),
            A.mode u m v ∈ ⨆ j ∈ ({i₀}ᶜ : Set ι), M j := by
  sorry

end OMA.S_mo_335090
