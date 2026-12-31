-- corrects: mo-291012
import Mathlib

/-!
# Cycle index of S_n × S_m evaluated at c_1 = c_2 = ... = c_{nm} = k

The MathOverflow question (https://mathoverflow.net/questions/291012) asks for the evaluation of
the cycle index of the product action of `S_n × S_m` on the `n × m` grid with all indeterminates
set to `k`, i.e. the number of `k`-colourings of an `n × m` grid up to independent row and column
permutations (OEIS A028657 / Harary's formula).

The earlier edition `mo-291012` was flagged because it only verified the single worked example
`n = 2, m = 3, k = 2` (`= 13`). This correction formalizes the general exact cycle-index formula
for all natural numbers `n`, `m`, and `k` (summing over all integer partitions `λ ⊢ n` and
`μ ⊢ m`, weighted by the inverse centralizer sizes `1 / (z(λ) z(μ))` and raised to the exponent
`∑_{r, s} gcd(r, s) * m_r(λ) * m_s(μ)`).

Source: https://mathoverflow.net/questions/291012
-/

namespace OMA.S_mo_291012_c2

/-- Two `k`-colourings of the `n × m` grid are equivalent if one is obtained from the other by
permuting rows and columns independently. -/
def gridSetoid (n m k : ℕ) : Setoid (Fin n → Fin m → Fin k) where
  r f g := ∃ (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)), ∀ i j, g (σ i) (τ j) = f i j
  iseqv :=
    { refl := fun _ => ⟨1, 1, fun _ _ => rfl⟩
      symm := by
        rintro f g ⟨σ, τ, h⟩
        exact ⟨σ⁻¹, τ⁻¹, fun i j => by simpa using (h (σ⁻¹ i) (τ⁻¹ j)).symm⟩
      trans := by
        rintro f g h ⟨σ, τ, h1⟩ ⟨σ', τ', h2⟩
        exact ⟨σ.trans σ', τ.trans τ', fun i j => by simp [h2, h1]⟩ }

/-- The centralizer size `z(p) = ∏_r r^{m_r} * m_r!` of a permutation with cycle-length partition
`p : Nat.Partition n`. -/
def partitionCentralizer {n : ℕ} (p : Nat.Partition n) : ℕ :=
  p.parts.prod * ∏ r ∈ p.parts.toFinset, Nat.factorial (p.parts.count r)

/-- The number of cycles of the product permutation `σ × τ` on `Fin n × Fin m` for permutations
with cycle-length partitions `p ⊢ n` and `q ⊢ m`, namely `∑_{r, s} gcd(r, s) * m_r(p) * m_s(q)`. -/
def productCycleCount {n m : ℕ} (p : Nat.Partition n) (q : Nat.Partition m) : ℕ :=
  ∑ r ∈ p.parts.toFinset, ∑ s ∈ q.parts.toFinset,
    Nat.gcd r s * p.parts.count r * q.parts.count s

/-- General cycle-index evaluation of `S_n × S_m` at `c_1 = ... = c_{nm} = k`: for all `n, m, k`,
the number of equivalence classes of `k`-colourings of an `n × m` grid under row and column
permutations equals
`∑_{p ⊢ n} ∑_{q ⊢ m} k^(∑_{r,s} gcd(r, s) m_r(p) m_s(q)) / (z(p) * z(q))`. -/
theorem main : ∀ (n m k : ℕ),
    (Nat.card (Quotient (gridSetoid n m k)) : ℚ) =
      ∑ p : Nat.Partition n, ∑ q : Nat.Partition m,
        ((k : ℚ) ^ (productCycleCount p q)) /
          ((partitionCentralizer p : ℚ) * (partitionCentralizer q : ℚ)) := by
  sorry

end OMA.S_mo_291012_c2
