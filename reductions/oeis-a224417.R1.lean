import OMAStatements.S_oeis_a224417

-- Reduction oeis-a224417.R1 of A224417: Least prime p such that sum{k=0}^n Bk*x^{n-k} is irreducible modulo p, where B_k refers to the Bell number A000110(k).
-- Credit: @adavidzh

namespace OMA.R_oeis_a224417_R1
open OMA.S_oeis_a224417

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n → ∃ q : ℕ, q.Prime ∧ q + 1 < 4 * n ^ 2 ∧
    Irreducible (∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((Nat.bell k : ℕ) : ZMod q) * Polynomial.X ^ (n - k))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n → ∃ q : ℕ, q.Prime ∧ q + 1 < 4 * n ^ 2 ∧
    Irreducible (∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((Nat.bell k : ℕ) : ZMod q) * Polynomial.X ^ (n - k))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a224417.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a224417_R1
