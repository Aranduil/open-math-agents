import Mathlib

/-!
# Gal's gamma-positivity conjecture for flag rational homology spheres

Source: S. R. Gal, Real root conjecture fails for five- and higher-dimensional spheres,
https://arxiv.org/abs/math/0501046 (Conjecture 2.1.7); https://arxiv.org/abs/2612.19833 (the case of
`𝔽₂`-homology spheres).
Problem: https://lefttosolve.com/p/gal-gamma-positivity-flag-homology-spheres
Credit: @nlhoahiep

Let `d ≥ 1` and let `Δ` be a finite simplicial complex of dimension `d - 1` such that the link of
every face `σ`, including the empty face, has the reduced rational homology of the sphere of
dimension `d - 1 - |σ|`. Write its `h`-polynomial as
`∑ i ≤ d, f_{i-1} t^i (1 - t)^(d - i) = ∑ i ≤ d/2, γ_i t^i (1 + t)^(d - 2 i)`. If `Δ` is flag, must
every `γ_i` be nonnegative?

Conventions:
* A complex is a finite set of finite subsets of `Fin n` (the faces), closed under subsets and
  containing the empty face. Elements of `Fin n` need not all be vertices, so every finite complex
  is covered. Dimension `d - 1` means that `d` is the largest number of vertices of a face.
* Reduced simplicial homology over `ℚ` is written out. The chains on the faces with `k` vertices
  (dimension `k - 1`) are the functions `Finset (Fin n) → ℚ` supported on those faces; for `k = 0`
  this is the span of the empty face, which makes the homology reduced. The boundary of a face
  `ρ = {v₀ < v₁ < ⋯}` is `∑ i, (-1)^i (ρ \ {v_i})`; so the coefficient of `∂ c` at `τ` is the sum over
  `v ∉ τ` of `(-1)^#{u ∈ τ | u < v} · c (τ ∪ {v})`.
* `K` has the reduced rational homology of the sphere `S^(m-1)` when for every `k` the cycles on
  `k` vertices have the dimension of the boundaries, plus one if `k = m`. For `m = 0` this says
  that `K` has the homology of `S^(-1)`, the complex whose only face is empty.
* The Dehn–Sommerville relations hold for these complexes, so the coefficients `γ_i` exist and are
  unique; `main` therefore asks for nonnegative `γ_i` with the displayed identity. Its negation
  answers the question too.
-/

namespace OMA.S_gal_gamma_positivity_flag_homology_spheres

open Polynomial

/-- `K` is the set of faces of a simplicial complex: it contains the empty face and is closed under
taking subsets. -/
def IsComplex {n : ℕ} (K : Finset (Finset (Fin n))) : Prop :=
  ∅ ∈ K ∧ ∀ σ ∈ K, ∀ τ ⊆ σ, τ ∈ K

/-- `K` has dimension `d - 1`: the largest faces have `d` vertices. -/
def HasDim {n : ℕ} (K : Finset (Finset (Fin n))) (d : ℕ) : Prop :=
  (∀ σ ∈ K, σ.card ≤ d) ∧ ∃ σ ∈ K, σ.card = d

/-- `K` is flag: every set of vertices whose distinct pairs are edges is a face. -/
def IsFlag {n : ℕ} (K : Finset (Finset (Fin n))) : Prop :=
  ∀ s : Finset (Fin n), (∀ v ∈ s, {v} ∈ K) → (∀ u ∈ s, ∀ v ∈ s, u ≠ v → {u, v} ∈ K) → s ∈ K

/-- The link of `σ` in `K`. -/
def link {n : ℕ} (K : Finset (Finset (Fin n))) (σ : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  K.filter fun τ => Disjoint τ σ ∧ τ ∪ σ ∈ K

/-- The rational chains on the faces of `K` with `k` vertices. -/
def chains {n : ℕ} (K : Finset (Finset (Fin n))) (k : ℕ) : Submodule ℚ (Finset (Fin n) → ℚ) where
  carrier := {c | ∀ τ, ¬ (τ ∈ K ∧ τ.card = k) → c τ = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb τ h => by simp [ha τ h, hb τ h]
  smul_mem' := fun r _ ha τ h => by simp [ha τ h]

/-- The simplicial boundary map. -/
def boundary (n : ℕ) : (Finset (Fin n) → ℚ) →ₗ[ℚ] (Finset (Fin n) → ℚ) where
  toFun c τ := ∑ v ∈ τᶜ, (-1) ^ (τ.filter fun u => u < v).card * c (insert v τ)
  map_add' a b := by
    funext τ
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r a := by
    funext τ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring

/-- `K` has the reduced rational homology of the sphere `S^(m-1)`: at every size `k`, the cycles
have the dimension of the boundaries, plus one exactly when `k = m`. -/
def HasSphereHomology {n : ℕ} (K : Finset (Finset (Fin n))) (m : ℕ) : Prop :=
  ∀ k : ℕ, Module.finrank ℚ ↥(chains K k ⊓ LinearMap.ker (boundary n)) =
    Module.finrank ℚ ↥((chains K (k + 1)).map (boundary n)) + if k = m then 1 else 0

/-- `K` is a rational homology sphere of dimension `d - 1`: the link of every face `σ` has the
reduced rational homology of `S^(d-1-|σ|)`. (Here `|σ| ≤ d` by `HasDim`.) -/
def IsHomologySphere {n : ℕ} (K : Finset (Finset (Fin n))) (d : ℕ) : Prop :=
  IsComplex K ∧ HasDim K d ∧ ∀ σ ∈ K, HasSphereHomology (link K σ) (d - σ.card)

/-- The `h`-polynomial `∑ i ≤ d, f_{i-1} t^i (1 - t)^(d - i)`, where `f_{i-1}` is the number of faces
with `i` vertices. -/
noncomputable def hPoly {n : ℕ} (K : Finset (Finset (Fin n))) (d : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range (d + 1),
    C ((K.filter fun σ => σ.card = i).card : ℚ) * X ^ i * (1 - X) ^ (d - i)

/-- Every flag rational homology sphere has a nonnegative gamma vector. (A proof of the negation
answers the question too.) -/
theorem main : ∀ (n d : ℕ) (K : Finset (Finset (Fin n))), 1 ≤ d → IsHomologySphere K d → IsFlag K →
    ∃ γ : ℕ → ℚ, (∀ i ≤ d / 2, 0 ≤ γ i) ∧
      hPoly K d = ∑ i ∈ Finset.range (d / 2 + 1), C (γ i) * X ^ i * (1 + X) ^ (d - 2 * i) := by
  sorry

end OMA.S_gal_gamma_positivity_flag_homology_spheres
