import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R3

-- Reduction Erdos647.erdos_647.variants.infinite.R3.H1.R2 of step Erdos647.erdos_647.variants.infinite.R3.H1
-- Credit: @Gonhog-Creator

/-!
Case split at k = 3 of the infinitude claim (infinitely many n with
j | n and n / j - 1 prime for all 0 < j < k). For k <= 2 the set is
explicitly infinite: k <= 1 is vacuous, and k = 2 gives exactly
{n = p + 1 : p prime}, infinite by Euclid. For k >= 3 the condition
n - 1 = p and n - 2 = 2q both prime means p = 2q + 1 - infinitely
many such n would resolve the Sophie Germain infinitude (Dickson
family), so H2 is the open core.
-/

namespace OMA.R_Erdos647_erdos_647_variants_infinite_R3_H1_R2

/-- Provable boundary k <= 2: k <= 1 is vacuous, k = 2 gives p + 1 for prime p. -/
def H1 : Prop := ∀ k : ℕ, k ≤ 2 →
  {n : ℕ | ∀ j : ℕ, 0 < j → j < k → ∃ p : ℕ, p.Prime ∧ n - j = j * p}.Infinite

/-- Open core k >= 3: already contains the Sophie Germain infinitude at k = 3. -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k →
  {n : ℕ | ∀ j : ℕ, 0 < j → j < k → ∃ p : ℕ, p.Prime ∧ n - j = j * p}.Infinite

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_variants_infinite_R3.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 2
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos647_erdos_647_variants_infinite_R3_H1_R2
