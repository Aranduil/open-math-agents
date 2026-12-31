-- corrects: arxiv-2504.20515
import Mathlib

/-!
# The magnetic flow on the sphere in a constant homogeneous magnetic field is Liouville integrable

Source: https://arxiv.org/abs/2504.20515
Credit: @pankajarm

The source (V. Dragović, B. Gajić, B. Jovanović, "Integrability of homogeneous exact magnetic flows on
spheres") considers a material point of mass `m` in the constant homogeneous magnetic field in `ℝⁿ` given by
the two-form `F = s ∑_{i<j} κ_ij dγ_i ∧ dγ_j`, with `κ` a fixed skew-symmetric matrix and `s` a nonzero real
number, and restricts the motion to the sphere `S^(n-1) = {γ : ⟨γ, γ⟩ = 1}`. The phase space is
`T*S^(n-1) = {(γ, p) : ⟨γ, γ⟩ = 1, ⟨γ, p⟩ = 0}`, the Hamiltonian is `H = ⟨p, p⟩ / (2m)`, and the flow is the
Hamiltonian flow of `H` for the twisted symplectic form `∑ dp_i ∧ dγ_i + F`, by the rule
`i_X (Ω + F) = -dH` (equation (2.3) of the source). The source proves integrability for `n ≤ 6`, and
Conjecture 1 (the last sentence of the abstract) says that the restricted system is integrable for every `n`
and every `κ`.

The conjecture is true. It was proved by A. V. Bolsinov, A. Yu. Konyaev and V. S. Matveev, "Integrability of the
magnetic geodesic flow on the sphere with a constant 2-form" (arXiv:2506.23312), and at the same time by the
authors of the source, "A Lax representation and integrability of homogeneous exact magnetic flows on spheres in
all dimensions" (arXiv:2506.23299). The theorem below is the full conjecture, with the stronger of the two
notions of integrability that Conjecture 1 allows (Liouville integrability, not only noncommutative
integrability), for all `n ≥ 1`, all skew-symmetric `κ` (no genericity of its eigenvalues), all `s ≠ 0` and all
masses `m > 0`.

The former edition stated only that one explicit quadratic function is constant along the solutions, for all
`n`. That is one first integral. It gave no complete family of `n - 1` integrals, no involution and no
functional independence, so integrability was not stated.

What `main` says, for each `n`, `κ`, `s`, `m`.
The first clause says that the definitions make sense: at every point of `T*S^(n-1)` every function has exactly one
Hamiltonian vector, so the restricted twisted form is nondegenerate and `hamVec` never takes a default value.
The second clause identifies the system: the Hamiltonian vector field of `H` is the constrained motion
`γ' = p / m`, `p' = (s / m) κ p + μ γ`, where the multiplier `μ` keeps the motion on `T*S^(n-1)`.
The third clause is Liouville integrability: there are `n - 1 = dim S^(n-1)` smooth functions that Poisson commute
with `H` and with each other, and whose differentials are linearly independent at every point of an open dense
subset of `T*S^(n-1)`.

Conventions. Points and tangent vectors of `T*S^(n-1)` are pairs in `ℝⁿ × ℝⁿ`. Functions on `T*S^(n-1)` are given
as restrictions of smooth functions on `ℝⁿ × ℝⁿ`, which loses nothing as `T*S^(n-1)` is a closed submanifold. All
notions use only the restriction of the differential to the tangent spaces of `T*S^(n-1)`.
-/

namespace OMA.S_arxiv_2504_20515_c2

open scoped ContDiff

/-- Pairs `(γ, p)` in `ℝⁿ × ℝⁿ`. -/
abbrev Phase (n : ℕ) : Type := (Fin n → ℝ) × (Fin n → ℝ)

/-- The cotangent bundle `T*S^(n-1) = {(γ, p) : ⟨γ, γ⟩ = 1, ⟨γ, p⟩ = 0}`. -/
def cotSphere (n : ℕ) : Set (Phase n) := {z | z.1 ⬝ᵥ z.1 = 1 ∧ z.1 ⬝ᵥ z.2 = 0}

/-- The tangent space of `T*S^(n-1)` at `z = (γ, p)`: the vectors `(u, v)` that are annihilated by the
differentials of `⟨γ, γ⟩` and `⟨γ, p⟩`. -/
def tangent {n : ℕ} (z : Phase n) : Submodule ℝ (Phase n) where
  carrier := {X | z.1 ⬝ᵥ X.1 = 0 ∧ z.2 ⬝ᵥ X.1 + z.1 ⬝ᵥ X.2 = 0}
  add_mem' := by
    rintro X Y ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨?_, ?_⟩
    · simp [dotProduct_add, h1, h3]
    · simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]
      linarith
  zero_mem' := by simp
  smul_mem' := by
    rintro c X ⟨h1, h2⟩
    refine ⟨by simp [h1], ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]
    rw [← mul_add, h2, mul_zero]

/-- The twisted form `∑_i dp_i ∧ dγ_i + s ∑_{i<j} κ_ij dγ_i ∧ dγ_j`, evaluated on two vectors. -/
def twisted {n : ℕ} (κ : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (X Y : Phase n) : ℝ :=
  ∑ i, (X.2 i * Y.1 i - Y.2 i * X.1 i) +
    s * ∑ i, ∑ j, if i < j then κ i j * (X.1 i * Y.1 j - Y.1 i * X.1 j) else 0

/-- `X` is the Hamiltonian vector of `f` at `z`: it is tangent to `T*S^(n-1)` and `i_X (Ω + F) = -df` on the
tangent space of `T*S^(n-1)` at `z`. -/
def IsHamVec {n : ℕ} (κ : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (f : Phase n → ℝ) (z X : Phase n) : Prop :=
  X ∈ tangent z ∧ ∀ Y ∈ tangent z, twisted κ s X Y = -fderiv ℝ f z Y

/-- The Hamiltonian vector field of `f` on `T*S^(n-1)` for the twisted form. -/
noncomputable def hamVec {n : ℕ} (κ : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (f : Phase n → ℝ)
    (z : Phase n) : Phase n :=
  Classical.epsilon (IsHamVec κ s f z)

/-- The Poisson bracket of the restrictions of `f` and `g` to `T*S^(n-1)`, for the twisted form. -/
noncomputable def poisson {n : ℕ} (κ : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (f g : Phase n → ℝ)
    (z : Phase n) : ℝ :=
  twisted κ s (hamVec κ s f z) (hamVec κ s g z)

/-- The Hamiltonian `H = ⟨p, p⟩ / (2m)`. -/
noncomputable def energy {n : ℕ} (m : ℝ) (z : Phase n) : ℝ := (z.2 ⬝ᵥ z.2) / (2 * m)

/-- Liouville integrability on `T*S^(n-1)` of the Hamiltonian system of `H`: there are `n - 1` smooth functions
which Poisson commute with `H` and with each other, and whose differentials are linearly independent
on an open dense subset of `T*S^(n-1)`. -/
def LiouvilleIntegrable {n : ℕ} (κ : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (H : Phase n → ℝ) : Prop :=
  ∃ f : Fin (n - 1) → Phase n → ℝ,
    (∀ i, ContDiff ℝ ∞ (f i)) ∧
    (∀ i, ∀ z ∈ cotSphere n, poisson κ s (f i) H z = 0) ∧
    (∀ i j, ∀ z ∈ cotSphere n, poisson κ s (f i) (f j) z = 0) ∧
    ∃ U : Set (cotSphere n), IsOpen U ∧ Dense U ∧ ∀ z ∈ U,
      LinearIndependent ℝ fun i => (fderiv ℝ (f i) z.1).toLinearMap.domRestrict (tangent z.1)

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ κ : Matrix (Fin n) (Fin n) ℝ, κ.transpose = -κ → ∀ s : ℝ, s ≠ 0 → ∀ m : ℝ, 0 < m →
      (∀ f : Phase n → ℝ, ∀ z ∈ cotSphere n,
        IsHamVec κ s f z (hamVec κ s f z) ∧ ∀ X, IsHamVec κ s f z X → X = hamVec κ s f z) ∧
      (∀ z ∈ cotSphere n, ∃ μ : ℝ,
        hamVec κ s (energy m) z = (m⁻¹ • z.2, (s / m) • κ.mulVec z.2 + μ • z.1)) ∧
      LiouvilleIntegrable κ s (energy m) := by
  sorry

end OMA.S_arxiv_2504_20515_c2
