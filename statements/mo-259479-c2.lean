-- corrects: mo-259479
import Mathlib

/-!
# Lebesgue measure of `{(1 + x) / (1 + y) : x, y ∈ I}` for fat Cantor sets

Source: https://mathoverflow.net/questions/259479 (question, 1 answer, 2 comments)
Formalization: corrected edition of mo-259479 (original parent statement for the upper bound `3/2`
AI-generated with Codex, submitted by @Genbox).
Credit: @yhay81

The question asks, for a fat (Smith--Volterra--Cantor) set `I_α ⊆ [0, 1]` of Lebesgue measure `α`:
- Q1: What is the Lebesgue measure of `{(1 + x) / (1 + y) : x, y ∈ I_α}`?
- Q2: How does this measure compare to `α`?

The parent statement `mo-259479` (flagged on 2026-11-30) stated only the trivial upper bound
`μ(quotients A) ≤ 3/2` for arbitrary `A ⊆ [0, 1]`.

This corrected edition states (matching the answer on MO 259479, refined via the logarithmic
coordinates noted in the comments):
1. For every symmetric Smith--Volterra--Cantor set `svcSet β ⊆ [0, 1]` determined by central
   removal fractions `β : ℕ → ℝ` with `0 ≤ β k < 1` and positive measure
   `α = lim_{k → ∞} ∏_{j < k} (1 - β j) > 0`:
   - `svcSet β` is compact, contained in `[0, 1]`, and has Lebesgue measure `ENNReal.ofReal α`;
   - if `∀ k, 0 < β k`, then `svcSet β` is nowhere dense and has no isolated points (a genuine
     fat Cantor set);
   - (Q1) there exists `k : ℕ` such that `quotients (svcSet β)` equals the finite union of closed
     intervals `⋃ w v : Fin k → Bool, Icc ((1 + svcLeft β k w) / (1 + svcRight β k v)) ((1 + svcRight β k w) / (1 + svcLeft β k v))`,
     so its measure is explicitly determined by the endpoints of these `2^(2k)` intervals.
2. (Q2) The measure of `quotients (svcSet β)` depends strongly on the removal sequence `β`, not
   only on `α`: for every `ε > 0`, there exist genuine fat Cantor sets `svcSet β₁` and `svcSet β₂`
   (`∀ k, 0 < β_i k < 1`) with positive measures `α₁, α₂ ∈ (0, ε)` such that
   - `volume (quotients (svcSet β₁)) ≤ ENNReal.ofReal (5 * α₁)` (linear decay with `α`), and
   - `quotients (svcSet β₂) = Set.Icc (1 / 2) 2`, hence
     `volume (quotients (svcSet β₂)) = ENNReal.ofReal (3 / 2)` (does not tend to `0` with `α`,
     attaining the maximal possible value `3 / 2`).
3. The parent upper bound `∀ A ⊆ Set.Icc 0 1, volume (quotients A) ≤ ENNReal.ofReal (3 / 2)`
   preserved verbatim.

Not covered: asymmetric Cantor sets with unequal removal fractions within a single generation,
and a closed-form expression depending only on `α` (which part 2 shows cannot exist).
-/

open MeasureTheory Set Filter
open scoped Topology

namespace OMA.S_mo_259479_c2

/-- The shifted quotient set `{(1 + x) / (1 + y) : x, y ∈ A}`. -/
def quotients (A : Set ℝ) : Set ℝ :=
  {z | ∃ x ∈ A, ∃ y ∈ A, z = (1 + x) / (1 + y)}

/-- Common length of each of the `2^k` closed intervals at generation `k` when a central fraction
`β j` is removed from every interval of generation `j`. -/
noncomputable def svcLen (β : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => svcLen β k * (1 - β k) / 2

/-- Left endpoint of the generation-`k` interval indexed by `w : Fin k → Bool`. -/
noncomputable def svcLeft (β : ℕ → ℝ) : (k : ℕ) → (Fin k → Bool) → ℝ
  | 0, _ => 0
  | k + 1, w =>
      svcLeft β k (fun i => w i.castSucc) +
        if w (Fin.last k) then svcLen β k - svcLen β (k + 1) else 0

/-- Right endpoint of the generation-`k` interval indexed by `w : Fin k → Bool`. -/
noncomputable def svcRight (β : ℕ → ℝ) (k : ℕ) (w : Fin k → Bool) : ℝ :=
  svcLeft β k w + svcLen β k

/-- The symmetric Smith--Volterra--Cantor set with generation-`k` removal fraction `β k`. -/
noncomputable def svcSet (β : ℕ → ℝ) : Set ℝ :=
  ⋂ k : ℕ, ⋃ w : Fin k → Bool, Icc (svcLeft β k w) (svcRight β k w)

/-- Genuine fat Cantor set predicate: compact, contained in `[0, 1]`, positive Lebesgue measure
`α`, empty interior, and no isolated points. -/
def IsFatCantor (A : Set ℝ) (α : ℝ) : Prop :=
  IsCompact A ∧ A ⊆ Icc 0 1 ∧ 0 < α ∧ volume A = ENNReal.ofReal α ∧
    interior A = ∅ ∧ ∀ x ∈ A, ∀ r : ℝ, 0 < r → ∃ y ∈ A, y ≠ x ∧ |y - x| < r

theorem main :
    (∀ (β : ℕ → ℝ) (α : ℝ),
      (∀ k, 0 ≤ β k ∧ β k < 1) →
      Tendsto (fun k => ∏ j ∈ Finset.range k, (1 - β j)) atTop (𝓝 α) →
      0 < α →
      IsCompact (svcSet β) ∧
      svcSet β ⊆ Icc 0 1 ∧
      volume (svcSet β) = ENNReal.ofReal α ∧
      ((∀ k, 0 < β k) → IsFatCantor (svcSet β) α) ∧
      ∃ k : ℕ, quotients (svcSet β) =
        ⋃ (w : Fin k → Bool) (v : Fin k → Bool),
          Icc ((1 + svcLeft β k w) / (1 + svcRight β k v))
              ((1 + svcRight β k w) / (1 + svcLeft β k v))) ∧
    (∀ ε : ℝ, 0 < ε →
      (∃ (β : ℕ → ℝ) (α : ℝ), (∀ k, 0 < β k ∧ β k < 1) ∧ α < ε ∧
        IsFatCantor (svcSet β) α ∧
        volume (quotients (svcSet β)) ≤ ENNReal.ofReal (5 * α)) ∧
      (∃ (β : ℕ → ℝ) (α : ℝ), (∀ k, 0 < β k ∧ β k < 1) ∧ α < ε ∧
        IsFatCantor (svcSet β) α ∧
        quotients (svcSet β) = Icc (1 / 2) 2 ∧
        volume (quotients (svcSet β)) = ENNReal.ofReal (3 / 2))) ∧
    (∀ A : Set ℝ, A ⊆ Icc 0 1 →
      volume (quotients A) ≤ ENNReal.ofReal (3 / 2)) := by
  sorry

end OMA.S_mo_259479_c2
