import OMAStatements.S_arxiv_2604_00822

/-!
Reduction R1 for `arxiv-2604.00822`.

Decomposes the superspecial genus-2 count formulas for primes `p ≥ 5` into the three residue
classes:
* `H1`: `p % 4 = 1`;
* `H2`: `p % 12 = 7`;
* `H3`: `p % 12 = 11`.
-/

namespace OMA.R_arxiv_2604_00822_R1

open Polynomial OMA.S_arxiv_2604_00822

/-- Superspecial count formula for primes `p ≥ 5` with `p % 4 = 1`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → p % 4 = 1 →
    2 * superspecialCount p = 3 * formClassNumber (-3 * (p : ℤ))

/-- Vanishing of superspecial count for primes `p ≥ 5` with `p % 12 = 7`. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → p % 12 = 7 →
    superspecialCount p = 0

/-- Superspecial count formula for primes `p ≥ 5` with `p % 12 = 11`. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → p % 12 = 11 →
    superspecialCount p = 3 * formClassNumber (-(p : ℤ))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2604_00822.main := by
  intro h1 h2 h3 p _ hp
  exact ⟨h1 p hp, h2 p hp, h3 p hp⟩

end OMA.R_arxiv_2604_00822_R1
