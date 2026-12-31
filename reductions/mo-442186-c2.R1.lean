import OMAStatements.S_mo_442186_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_442186_c2
open scoped Quaternion TensorProduct NumberField Matrix

/-!
Reduction of `mo-442186-c2` to the Shimura curve family `ℍ[ℚ, p, -2]` (`p ≡ 13 mod 24`)

We specialize the family to `K n = ℚ` and `s n = (p n, -2)` where `p n` is a strictly increasing
sequence of primes with `p n ≡ 13 [MOD 24]` and `p j ≡ 1 [MOD p i]` for `i < j`.

For every prime `p ≡ 13 [MOD 24]`:
* `B_p = ℍ[ℚ, p, -2]` has ramification set `{2, p}` (discriminant `2p`) and splits at `∞`.
* `e : ℝ ⊗[ℚ] B_p ≃ₐ[ℝ] M₂(ℝ)` sends `i ↦ [[√p, 0], [0, -√p]]` and `j ↦ [[0, 1], [-2, 0]]`.
* `O` is the explicit maximal order `ℤ·1 ⊕ ℤ·(1+i)/2 ⊕ ℤ·j ⊕ ℤ·(j+k)/2` of reduced
  discriminant `2p`.
* `H1` (proved in `mo-442186-c2.R1.H1`) establishes all algebraic and number-theoretic
  properties: nonvanishing parameters, division algebra, unique real place, existence of `e`
  and `O`, `IsOrder`, maximality of `O`, torsion-freeness of `projectiveNormOne ℚ e O`, and
  existence of infinitely many pairwise non-isomorphic algebras `B_{p n}`.
* `H2` (the single open step) is strictly easier than `main`: it fixes `K = ℚ`, the
  concrete family `B_p = ℍ[ℚ, p, -2]`, the explicit splitting `e`, and the explicit maximal
  order `O` (with `IsOrder` and torsion-freeness given as hypotheses), asking only for a
  finite-index even-genus surface subgroup of `projectiveNormOne ℚ e O`. In fact `H = ⊤`
  and `g = 1 + (p - 1) / 12` suffice, since `e₂(2p) = e₃(2p) = 0` and Eichler's volume formula
  gives `Area(X^{2p}) = 2π (p - 1) / 6 = 2π (2g - 2)`. Verified numerically for `p = 13`
  (complete Dirichlet domain, `max cosh(d) = 5.5`, area `≈ 4π`).
-/

namespace OMA.R_mo_442186_c2_R1

/-- Algebraic and number-theoretic properties of the family `ℍ[ℚ, p, -2]` (`p ≡ 13 [MOD 24]`). -/
def H1 : Prop :=
  (∀ (p : ℕ), p.Prime → p % 24 = 13 →
    (p : ℚ) ≠ 0 ∧ (-2 : ℚ) ≠ 0 ∧
    (∀ x y : QuaternionAt ℚ ((p : ℚ), -2), x * y = 0 → x = 0 ∨ y = 0) ∧
    (∀ w : ℚ →+* ℝ, w = algebraMap ℚ ℝ) ∧
    ∃ (e : (ℝ ⊗[ℚ] QuaternionAt ℚ ((p : ℚ), -2)) ≃ₐ[ℝ] RealMatrix)
      (O : Subalgebra (𝓞 ℚ) (QuaternionAt ℚ ((p : ℚ), -2))),
      (∀ q : QuaternionAt ℚ ((p : ℚ), -2),
        e ((1 : ℝ) ⊗ₜ[ℚ] q) =
          !![(q.re : ℝ) + (q.imI : ℝ) * Real.sqrt p, (q.imJ : ℝ) + (q.imK : ℝ) * Real.sqrt p;
             -2 * (q.imJ : ℝ) + 2 * (q.imK : ℝ) * Real.sqrt p, (q.re : ℝ) - (q.imI : ℝ) * Real.sqrt p]) ∧
      (∀ q : QuaternionAt ℚ ((p : ℚ), -2),
        q ∈ O ↔ ∃ c0 c1 c2 c3 : ℤ,
          q = ⟨(c0 : ℚ) + (c1 : ℚ) / 2, (c1 : ℚ) / 2, (c2 : ℚ) + (c3 : ℚ) / 2, (c3 : ℚ) / 2⟩) ∧
      IsOrder ℚ ((p : ℚ), -2) O ∧
      (∀ O' : Subalgebra (𝓞 ℚ) (QuaternionAt ℚ ((p : ℚ), -2)),
        IsOrder ℚ ((p : ℚ), -2) O' → O ≤ O' → O' = O) ∧
      (∀ x : projectiveNormOne ℚ e O, x ≠ 1 → ¬ IsOfFinOrder x)) ∧
  (∃ p : ℕ → ℕ, (∀ n, (p n).Prime ∧ p n % 24 = 13) ∧
    ∀ i j, i ≠ j →
      ¬ Nonempty (QuaternionAt ℚ ((p i : ℚ), -2) ≃+* QuaternionAt ℚ ((p j : ℚ), -2)))

/-- Hyperbolic geometry / Shimura curve step: for every prime `p ≡ 13 [MOD 24]`,
given the explicit real splitting `e` and explicit maximal order `O` of `ℍ[ℚ, p, -2]`
whose projective norm-one group is torsion-free, that group contains a finite-index
surface subgroup of even genus `g ≥ 2` (in fact `H = ⊤` and `g = 1 + (p - 1) / 12` work). -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → p % 24 = 13 →
    ∀ (e : (ℝ ⊗[ℚ] QuaternionAt ℚ ((p : ℚ), -2)) ≃ₐ[ℝ] RealMatrix)
      (O : Subalgebra (𝓞 ℚ) (QuaternionAt ℚ ((p : ℚ), -2))),
      (∀ q : QuaternionAt ℚ ((p : ℚ), -2),
        e ((1 : ℝ) ⊗ₜ[ℚ] q) =
          !![(q.re : ℝ) + (q.imI : ℝ) * Real.sqrt p, (q.imJ : ℝ) + (q.imK : ℝ) * Real.sqrt p;
             -2 * (q.imJ : ℝ) + 2 * (q.imK : ℝ) * Real.sqrt p, (q.re : ℝ) - (q.imI : ℝ) * Real.sqrt p]) →
      (∀ q : QuaternionAt ℚ ((p : ℚ), -2),
        q ∈ O ↔ ∃ c0 c1 c2 c3 : ℤ,
          q = ⟨(c0 : ℚ) + (c1 : ℚ) / 2, (c1 : ℚ) / 2, (c2 : ℚ) + (c3 : ℚ) / 2, (c3 : ℚ) / 2⟩) →
      IsOrder ℚ ((p : ℚ), -2) O →
      (∀ x : projectiveNormOne ℚ e O, x ≠ 1 → ¬ IsOfFinOrder x) →
      ∃ (g : ℕ) (H : Subgroup (projectiveNormOne ℚ e O)),
        2 ≤ g ∧ Even g ∧ H.FiniteIndex ∧ Nonempty (H ≃* surfaceGroup g)

theorem main : H1 → H2 → type_of% @OMA.S_mo_442186_c2.main := by
  intro ⟨hprop, p, hp_prime, hp_noniso⟩ hsurf
  refine ⟨fun _ => ℚ, fun _ => inferInstance, fun _ => inferInstance,
    fun n => ((p n : ℚ), -2), fun _ => inferInstance, ?_, hp_noniso⟩
  intro n
  have hpr : (p n).Prime := (hp_prime n).1
  have hmod : p n % 24 = 13 := (hp_prime n).2
  obtain ⟨h1, h2, hdiv, huniq, e, O, he, hO, hord, hmax, htf⟩ := hprop (p n) hpr hmod
  refine ⟨h1, h2, hdiv, algebraMap ℚ ℝ, fun w _ => huniq w, ?_⟩
  exact ⟨e, O, hord, hmax, hsurf (p n) hpr hmod e O he hO hord htf⟩

end OMA.R_mo_442186_c2_R1
