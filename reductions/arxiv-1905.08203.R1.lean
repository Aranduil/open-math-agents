import OMAStatements.S_arxiv_1905_08203

/-!
# Dimension-by-Dimension Critical-Exponent Reduction for `arxiv-1905.08203`

Decomposes the multi-bubble quantitative critical Sobolev stability theorem (`3 ≤ n ≤ 5`) into
its three distinct critical-exponent dimensions:
- `H1`: dimension `n = 3` (quintic critical power `(n + 2) / (n - 2) = 5`),
- `H2`: dimension `n = 4` (cubic critical power `(n + 2) / (n - 2) = 3`),
- `H3`: dimension `n = 5` (sub-cubic critical power `(n + 2) / (n - 2) = 7 / 3`).
-/

open OMA.S_arxiv_1905_08203

namespace OMA.R_arxiv_1905_08203_R1

/-- Dimension `n = 3` (quintic critical Sobolev exponent `5`). -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (u : Space 3 → ℝ) (g : Space 3 → Space 3), HasWeakGradient u g →
        ∀ (z : Fin m → Space 3) (s : Fin m → ℝ),
          (∀ i, 0 < s i) → Interacting δ z s → gradientError g z s ≤ δ →
          ∃ (newCenter : Fin m → Space 3) (newScale : Fin m → ℝ),
            let bound := C * residualNorm u g
            (∀ i, 0 < newScale i) ∧ gradientError g newCenter newScale ≤ bound ∧
            ∀ i j, i ≠ j →
              (∫ x, Real.rpow (bubble (newCenter i) (newScale i) x) (criticalPower 3) *
                bubble (newCenter j) (newScale j) x) ≤ bound

/-- Dimension `n = 4` (cubic critical Sobolev exponent `3`). -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (u : Space 4 → ℝ) (g : Space 4 → Space 4), HasWeakGradient u g →
        ∀ (z : Fin m → Space 4) (s : Fin m → ℝ),
          (∀ i, 0 < s i) → Interacting δ z s → gradientError g z s ≤ δ →
          ∃ (newCenter : Fin m → Space 4) (newScale : Fin m → ℝ),
            let bound := C * residualNorm u g
            (∀ i, 0 < newScale i) ∧ gradientError g newCenter newScale ≤ bound ∧
            ∀ i j, i ≠ j →
              (∫ x, Real.rpow (bubble (newCenter i) (newScale i) x) (criticalPower 4) *
                bubble (newCenter j) (newScale j) x) ≤ bound

/-- Dimension `n = 5` (critical Sobolev exponent `7 / 3`). -/
def H3 : Prop :=
  ∀ m : ℕ, 0 < m →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (u : Space 5 → ℝ) (g : Space 5 → Space 5), HasWeakGradient u g →
        ∀ (z : Fin m → Space 5) (s : Fin m → ℝ),
          (∀ i, 0 < s i) → Interacting δ z s → gradientError g z s ≤ δ →
          ∃ (newCenter : Fin m → Space 5) (newScale : Fin m → ℝ),
            let bound := C * residualNorm u g
            (∀ i, 0 < newScale i) ∧ gradientError g newCenter newScale ≤ bound ∧
            ∀ i j, i ≠ j →
              (∫ x, Real.rpow (bubble (newCenter i) (newScale i) x) (criticalPower 5) *
                bubble (newCenter j) (newScale j) x) ≤ bound

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1905_08203.main := by
  intro h1 h2 h3 n m hn3 hn5 hm
  interval_cases n
  · exact h1 m hm
  · exact h2 m hm
  · exact h3 m hm

end OMA.R_arxiv_1905_08203_R1
