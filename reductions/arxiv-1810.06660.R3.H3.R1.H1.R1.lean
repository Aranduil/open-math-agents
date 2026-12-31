import OMAReductions.R_arxiv_1810_06660_R3_H3_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_arxiv_1810_06660_R3_H3_R1_H1_R1

def H1 : Prop :=
  ∀ n k ℓ μ d f g : ℕ, n ≤ 150 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsSRGWith n k ℓ μ →
    Gᶜ.IsSRGWith n (n - k - 1) (n + μ - 2 * k - 2) (n + ℓ - 2 * k) →
    100 < n → 18 < k → 18 < n - k - 1 → 2 * k < n → ℓ + 2 ≤ k → 1 ≤ μ → μ < k →
    0 < d → ((ℓ : ℤ) - μ) ^ 2 + 4 * ((k : ℤ) - μ) = (d : ℤ) ^ 2 →
    f + g = n - 1 →
    2 * (k : ℤ) + ((n : ℤ) - 1) * ((ℓ : ℤ) - μ) + ((f : ℤ) - g) * (d : ℤ) = 0 →
    G.Connected → Even n → G.lineGraph.Colorable k

def H2 : Prop :=
  ∀ n k ℓ μ d f g : ℕ, 150 < n → n ≤ 300 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsSRGWith n k ℓ μ →
    Gᶜ.IsSRGWith n (n - k - 1) (n + μ - 2 * k - 2) (n + ℓ - 2 * k) →
    100 < n → 18 < k → 18 < n - k - 1 → 2 * k < n → ℓ + 2 ≤ k → 1 ≤ μ → μ < k →
    0 < d → ((ℓ : ℤ) - μ) ^ 2 + 4 * ((k : ℤ) - μ) = (d : ℤ) ^ 2 →
    f + g = n - 1 →
    2 * (k : ℤ) + ((n : ℤ) - 1) * ((ℓ : ℤ) - μ) + ((f : ℤ) - g) * (d : ℤ) = 0 →
    G.Connected → Even n → G.lineGraph.Colorable k

theorem main : H1 → H2 → OMA.R_arxiv_1810_06660_R3_H3_R1.H1 := by
  intro h1 h2 n k ℓ μ d f g hhi
  by_cases h : n ≤ 150
  · exact h1 n k ℓ μ d f g h
  · exact h2 n k ℓ μ d f g (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_1810_06660_R3_H3_R1_H1_R1
