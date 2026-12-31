import OMAStatements.S_oeis_a236389

-- Reduction oeis-a236389.R1 of A236389: a(n) = |{0 < k < n: m = phi(k)/2 + phi(n-k)/12 is an integer with 2^m*p(m) + 1 prime}|, where p(.) is the partition function (A000
-- Credit: @adavidzh

namespace OMA.R_oeis_a236389_R1
open OMA.S_oeis_a236389

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 56 < n → ∃ k ∈ Finset.Ioo 0 n, ∃ m : ℕ,
    (m : ℚ) = (Nat.totient k : ℚ) / 2 + (Nat.totient (n - k) : ℚ) / 12 ∧
    (2 ^ m * Fintype.card (Nat.Partition m) + 1).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 56 < n → ∃ k ∈ Finset.Ioo 0 n, ∃ m : ℕ,
    (m : ℚ) = (Nat.totient k : ℚ) / 2 + (Nat.totient (n - k) : ℚ) / 12 ∧
    (2 ^ m * Fintype.card (Nat.Partition m) + 1).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a236389.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a236389_R1
