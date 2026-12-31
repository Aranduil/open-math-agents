import OMAStatements.S_operator_b_positivity_jack_characters

-- Reduction operator-b-positivity-jack-characters.R1
-- Factors Thibon's operator b-positivity conjecture for stable Jack characters into:
--   H1: the infinite all-ones family mu = 1^M (M >= 0), where Delta_{1^M}(alpha) acts as the
--       alpha-independent falling-factorial degree scalar N^(M) = N(N-1)...(N-M+1), admitting an
--       explicit b-independent nonnegative-integer diagonal Heisenberg normal ordering;
--   H2: the non-trivial partitions mu containing at least one part >= 2.

namespace OMA.R_operator_b_positivity_jack_characters_R1

open OMA.S_operator_b_positivity_jack_characters

/-- Operator `b`-positivity for the infinite family of all-ones partitions `μ = 1^M` (`M : ℕ`). -/
def H1 : Prop :=
  ∀ (M : ℕ) (mu : Nat.Partition M), (∀ r ∈ mu.parts, r = 1) →
    ∃ c : ∀ k : ℕ, Nat.Partition k → Nat.Partition k → Polynomial ℕ,
      ∀ (N : ℕ) (α : ℚ), 0 < α →
        ∀ (J : Nat.Partition N → Nat.Partition N → ℚ), IsJackFamily N α J →
          ∀ nu : Nat.Partition N,
            IsDeltaAction mu N J (basisVec nu) (normalOrderAction c α nu)

/-- Operator `b`-positivity for partitions `μ` having at least one part `≥ 2`. -/
def H2 : Prop :=
  ∀ (M : ℕ) (mu : Nat.Partition M), (∃ r ∈ mu.parts, 2 ≤ r) →
    ∃ c : ∀ k : ℕ, Nat.Partition k → Nat.Partition k → Polynomial ℕ,
      ∀ (N : ℕ) (α : ℚ), 0 < α →
        ∀ (J : Nat.Partition N → Nat.Partition N → ℚ), IsJackFamily N α J →
          ∀ nu : Nat.Partition N,
            IsDeltaAction mu N J (basisVec nu) (normalOrderAction c α nu)

theorem main : H1 → H2 → type_of% @OMA.S_operator_b_positivity_jack_characters.main := by
  intro hOnes hGeTwo M mu
  by_cases hAll : ∀ r ∈ mu.parts, r = 1
  · exact hOnes M mu hAll
  · push_neg at hAll
    rcases hAll with ⟨r, hr, hrne⟩
    have hrpos : 0 < r := mu.parts_pos hr
    exact hGeTwo M mu ⟨r, hr, by omega⟩

end OMA.R_operator_b_positivity_jack_characters_R1
