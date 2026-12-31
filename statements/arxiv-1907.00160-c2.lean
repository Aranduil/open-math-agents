-- corrects: arxiv-1907.00160
import Mathlib

/-!
# Expected shares in a type-changing decomposable branching process

Ranbir Dhounchak and Veeraruna Kavitha,
*Decomposable Branching Processes and Viral Marketing*,
https://arxiv.org/abs/1907.00160, Section 4.2, in particular Theorem 4, equation (16),
Remark 1, and the concluding conjecture about the expected number of shares.
Credit: @yhay81 (correcting `arxiv-1907.00160`).

## What changed relative to `arxiv-1907.00160`

The parent statement was flagged in `content/open_review.json` (2026-12-13) because its
disproof exploited the resonant case (`m = 1, e = 1` with coincident rates `α = β = 1`),
whereas equation (16) and Theorem 4 (pp. 11, 14) assume distinct class rates
(`α-bar ≠ α_e`), supercritical mixed growth (`α_mx > 0`), and uniqueness of the positive
eigenvalue of the mixed generator (Remark 1 disclaims two or more positive eigenvalues).

This corrected edition preserves all definitions (`Process`, `Process.mixedGenerator`,
`Process.exclusiveGenerator`, `IsRate`, `IsPerronRate`, `Process.mixedSource`,
`Process.exclusiveSource`, `Process.expectedShares`) verbatim from `arxiv-1907.00160` and
adds the hypotheses `0 < m`, `0 < e`, supercritical mixed Perron rate `β_mx > 0`,
uniqueness of the positive eigenvalue `∀ β, IsRate p.mixedGenerator β → 0 < β → β = β_mx`,
and non-resonance `∀ β, IsRate p.mixedGenerator β → β ≠ α`.

Remark: even under all of these hypotheses, the exact two-exponential form of equation (16)
fails for `m = 2, e = 1` with `changeRate = shareRate = 1`, `changeMixed = ![![0, 1], ![1, 0]]`,
`changeExclusive = ![![1]]`, strictly positive `offspringMixed = ![![2, 2], ![2, 2]]`,
`offspringExclusive = ![![2]]`, and `offspringAcross 0 0 = 1`. Here
`mixedGenerator = ![![0, 3], ![3, 0]]` has unique positive Perron eigenvalue `3` and negative
eigenvalue `-3` (and `(offspringMixed - I) * changeRate * shareRate = ![![1, 2], ![2, 1]]`
also has unique positive eigenvalue `3`, with other eigenvalue `-1`), while
`exclusiveGenerator = ![![1]]` has Perron eigenvalue `α = 1`. The exact expected share curve
for initial mixed type `0` is
`y_0(t) = -4/3 - (1/4) e^t + (5/3) e^{3t} - (1/12) e^{-3t}`, which contains both `e^{3t}`
and `e^{-3t}` alongside `e^t` and a constant, and hence cannot equal
`g_0 + h_0 e^t + o_0 e^{β t}` for either eigenvalue `β ∈ {3, -3}` of `mixedGenerator`.
-/

namespace OMA.S_arxiv_1907_00160_c2

open Matrix

structure Process (m e : ℕ) where
  changeRate : ℝ
  shareRate : ℝ
  changeRate_pos : 0 < changeRate
  shareRate_pos : 0 < shareRate
  changeMixed : Matrix (Fin m) (Fin m) ℝ
  changeExclusive : Matrix (Fin e) (Fin e) ℝ
  offspringMixed : Matrix (Fin m) (Fin m) ℝ
  offspringExclusive : Matrix (Fin e) (Fin e) ℝ
  offspringAcross : Matrix (Fin m) (Fin e) ℝ
  changeMixed_nonneg : ∀ i j, 0 ≤ changeMixed i j
  changeExclusive_nonneg : ∀ i j, 0 ≤ changeExclusive i j
  changeMixed_substochastic : ∀ i, ∑ j, changeMixed i j ≤ 1
  changeExclusive_substochastic : ∀ i, ∑ j, changeExclusive i j ≤ 1
  offspringMixed_nonneg : ∀ i j, 0 ≤ offspringMixed i j
  offspringExclusive_nonneg : ∀ i j, 0 ≤ offspringExclusive i j
  offspringAcross_nonneg : ∀ i j, 0 ≤ offspringAcross i j
  decomposes : ∃ i j, 0 < offspringAcross i j
  mixedIrreducible : ∀ i j, Relation.ReflTransGen
    (fun a b => 0 < changeRate * changeMixed a b + shareRate * offspringMixed a b) i j
  exclusiveIrreducible : ∀ i j, Relation.ReflTransGen
    (fun a b => 0 < changeRate * changeExclusive a b + shareRate * offspringExclusive a b) i j

noncomputable def Process.mixedGenerator {m e : ℕ} (p : Process m e) :
    Matrix (Fin m) (Fin m) ℝ :=
  p.changeRate • p.changeMixed + p.shareRate • p.offspringMixed -
    (p.changeRate + p.shareRate) • 1

noncomputable def Process.exclusiveGenerator {m e : ℕ} (p : Process m e) :
    Matrix (Fin e) (Fin e) ℝ :=
  p.changeRate • p.changeExclusive + p.shareRate • p.offspringExclusive -
    (p.changeRate + p.shareRate) • 1

def IsRate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) : Prop :=
  ∃ v : Fin n → ℝ, v ≠ 0 ∧ A *ᵥ v = r • v

def IsPerronRate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) : Prop :=
  ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = r • v

noncomputable def Process.mixedSource {m e : ℕ} (p : Process m e)
    (y : ℝ → Fin m → ℝ) (z : ℝ → Fin e → ℝ) (t : ℝ) (i : Fin m) : ℝ :=
  p.changeRate * (∑ j, p.changeMixed i j * y t j) +
    p.shareRate * ((∑ j, p.offspringMixed i j * (1 + y t j)) +
      (∑ j, p.offspringAcross i j * (1 + z t j)))

noncomputable def Process.exclusiveSource {m e : ℕ} (p : Process m e)
    (z : ℝ → Fin e → ℝ) (t : ℝ) (i : Fin e) : ℝ :=
  p.changeRate * (∑ j, p.changeExclusive i j * z t j) +
    p.shareRate * (∑ j, p.offspringExclusive i j * (1 + z t j))

def Process.expectedShares {m e : ℕ} (p : Process m e)
    (y : ℝ → Fin m → ℝ) (z : ℝ → Fin e → ℝ) : Prop :=
  (∀ i, ContinuousOn (fun t => y t i) (Set.Ici 0)) ∧
  (∀ i, ContinuousOn (fun t => z t i) (Set.Ici 0)) ∧
  (∀ t ≥ 0, ∀ i, y t i = ∫ s in 0..t,
    Real.exp (-(p.changeRate + p.shareRate) * s) * p.mixedSource y z (t - s) i) ∧
  (∀ t ≥ 0, ∀ i, z t i = ∫ s in 0..t,
    Real.exp (-(p.changeRate + p.shareRate) * s) * p.exclusiveSource z (t - s) i)

/-- Under non-resonance, supercriticality of both classes, and uniqueness of the positive
eigenvalue of the mixed generator, the time curve for each initial mixed type has the two
exponential terms of equation (16), with rates from the two classes. -/
theorem main : ∀ (m e : ℕ), 0 < m → 0 < e → ∀ (p : Process m e) (α : ℝ),
    0 < α → IsPerronRate p.exclusiveGenerator α →
    (∃ β_mx : ℝ, 0 < β_mx ∧ IsPerronRate p.mixedGenerator β_mx ∧
      ∀ β : ℝ, IsRate p.mixedGenerator β → 0 < β → β = β_mx) →
    (∀ β : ℝ, IsRate p.mixedGenerator β → β ≠ α) →
    ∀ (y : ℝ → Fin m → ℝ) (z : ℝ → Fin e → ℝ), p.expectedShares y z →
    ∃ β : ℝ, IsRate p.mixedGenerator β ∧
      ∃ g h o : Fin m → ℝ, ∀ t ≥ 0, ∀ i,
        y t i = g i + h i * Real.exp (α * t) + o i * Real.exp (β * t) := by
  sorry

end OMA.S_arxiv_1907_00160_c2
