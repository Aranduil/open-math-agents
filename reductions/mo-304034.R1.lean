import OMAStatements.S_mo_304034
import Mathlib

/-!
Reduction of `mo-304034` (vanishing of L² harmonic (p, q)-forms outside middle degree for a
bounded global Kähler potential) into two modular steps:

1. `H1` (proved in `proofs/mo-304034.R1.H1.lean`): Completeness-to-cutoffs. From `[CompleteSpace Y]`
   and the local auxiliary metric comparison in `potential n f`, construct smooth compactly
   supported cutoff functions `χ : Y → ℝ` equal to `1` on any given compact set `K` with
   Riemannian gradient norm `|dχ|_g ≤ ε` for any `ε > 0`.
2. `H2` (open step, strictly easier than `mo-304034`): Vanishing of L² harmonic `(p, q)`-forms
   for `1 ≤ n` and `p + q ≠ n` on a second-countable complex manifold with a bounded smooth
   strictly plurisubharmonic potential `f` that ALREADY admits such smooth gradient-bounded
   compactly supported cutoffs.

Why `H2` is strictly easier than `mo-304034`:
- `[CompleteSpace Y]` and the local auxiliary distance bound in `potential n f` are completely
  eliminated; the entire intrinsic chain-distance, Hopf-Rinow compactness, local Euclidean
  mollification, and biholomorphic metric-invariance smoothing layer is closed by `H1`.
- The `n = 0` degenerate case is closed directly in `main`.
- `H2` isolates the pure Kähler / L² Hodge core: weighted Bochner-Kodaira-Nakano identity with
  weight `φ = ±f`, Andreotti-Vesentini density using the supplied cutoffs `χ`, Riesz
  representation, and the cutoff limit `ε → 0`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_304034_R1

open OMA.S_mo_304034
open MeasureTheory Manifold
open scoped ContDiff

noncomputable section

/-- Step 1 (closed): Completeness + local distance comparison in `potential n f` yields
smooth compactly supported cutoffs with arbitrarily small Riemannian gradient norm. -/
def H1 : Prop :=
  ∀ (n : ℕ) (Y : Type) [MetricSpace Y] [CompleteSpace Y]
    [ChartedSpace (Model n) Y] [IsManifold 𝓘(ℂ, Model n) ∞ Y]
    (f : Y → ℝ), potential n f →
    ∀ (K : Set Y), IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ χ : Y → ℝ,
        HasCompactSupport χ ∧
        (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
        (∀ y ∈ K, χ y = 1) ∧
        (∀ c : Chart n Y, ContDiffOn ℝ ∞ (χ ∘ c.val.symm) c.val.target) ∧
        (∀ c : Chart n Y, ∀ x ∈ c.val.target, ∀ v : Model n,
          |fderiv ℝ (χ ∘ c.val.symm) x v| ≤ ε * Real.sqrt (metric (f ∘ c.val.symm) x v v))

/-- Step 2 (open): L² harmonic `(p, q)`-forms with `p + q ≠ n` vanish for `1 ≤ n` on any
second-countable complex manifold with a bounded smooth global Kähler potential admitting
a smooth gradient-bounded cutoff exhaustion. -/
def H2 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (Y : Type) [MetricSpace Y] [SecondCountableTopology Y]
      [ChartedSpace (Model n) Y] [IsManifold 𝓘(ℂ, Model n) ∞ Y]
      (f : Y → ℝ),
      ((∃ B : ℝ, ∀ y, |f y| ≤ B) ∧
        ∀ c : Chart n Y, let h := f ∘ c.val.symm
          ContDiffOn ℝ ∞ h c.val.target ∧
          ∀ x ∈ c.val.target, ∀ v : Model n, v ≠ 0 → 0 < metric h x v v) →
      (∀ (K : Set Y), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ χ : Y → ℝ,
          HasCompactSupport χ ∧
          (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
          (∀ y ∈ K, χ y = 1) ∧
          (∀ c : Chart n Y, ContDiffOn ℝ ∞ (χ ∘ c.val.symm) c.val.target) ∧
          (∀ c : Chart n Y, ∀ x ∈ c.val.target, ∀ v : Model n,
            |fderiv ℝ (χ ∘ c.val.symm) x v| ≤ ε * Real.sqrt (metric (f ∘ c.val.symm) x v v))) →
      ∀ p q : ℕ, p + q ≠ n → ∀ a : Chart n Y → Form n (p + q),
        harmonic p q f a → ∀ (c : Chart n Y) (x : Model n), x ∈ c.val.target → a c x = 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_304034.main := by
  intro h1 h2 n Y _ _ _ _ _ f hf p q hpq a ha c x hx
  by_cases hn : n = 0
  · subst hn
    have hpos : 0 < p + q := Nat.pos_of_ne_zero hpq
    ext v
    have hv0 : v ⟨0, hpos⟩ = 0 := Subsingleton.elim _ _
    exact (a c x).map_coord_zero ⟨0, hpos⟩ hv0
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    exact h2 n hn1 Y f
      ⟨hf.1, fun d => ⟨(hf.2 d).1, fun z hz => ((hf.2 d).2 z hz).1⟩⟩
      (h1 n Y f hf) p q hpq a ha c x hx

end

end OMA.R_mo_304034_R1
