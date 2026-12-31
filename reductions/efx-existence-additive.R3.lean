import OMAStatements.S_efx_existence_additive

/-!
A split by whether every set of goods has a core structure or contains a good
that all agents rank among the least in that set. It proves nothing by itself.

In a core each agent has nonnegative low and high values, possibly equal.
Each good is worth the low or the high, with a private bonus above the high
allowed only if every other agent gives it their own low. Common least goods
may be peeled off until a core remains.

Jin and Tao (2025) prove EFX for positive personalized bivalued valuations.
Byrka, Malinka and Ponitka (2025, Theorem 2) state the EFX existence result
for personalized bivalued valuations.
Plaut and Roughgarden (2020, Section 6) insert goods in descending order into
unenvied bundles for additive valuations with identical rankings.
-/

namespace OMA.R_efx_existence_additive_R3

open OMA.S_efx_existence_additive

/-- Complete EFX exists when every set of goods is a core or has a common least good. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (v : Fin n → Fin m → ℝ), 0 < n → (∀ i g, 0 ≤ v i g) →
    (∀ S : Finset (Fin m),
      (∃ b a : Fin n → ℝ, (∀ i, 0 ≤ b i ∧ b i ≤ a i) ∧
        (∀ i, ∀ g ∈ S, v i g = b i ∨ a i ≤ v i g) ∧
        ∀ i, ∀ g ∈ S, a i < v i g → ∀ j, j ≠ i → v j g = b j) ∨
      ∃ g ∈ S, ∀ i, ∀ x ∈ S, v i g ≤ v i x) →
    ∃ a : Fin m → Fin n, IsEFX v a

/-- Complete EFX exists when some set of goods lacks both the core structure and a common least good. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (v : Fin n → Fin m → ℝ), 0 < n → (∀ i g, 0 ≤ v i g) →
    ¬ (∀ S : Finset (Fin m),
      (∃ b a : Fin n → ℝ, (∀ i, 0 ≤ b i ∧ b i ≤ a i) ∧
        (∀ i, ∀ g ∈ S, v i g = b i ∨ a i ≤ v i g) ∧
        ∀ i, ∀ g ∈ S, a i < v i g → ∀ j, j ≠ i → v j g = b j) ∨
      ∃ g ∈ S, ∀ i, ∀ x ∈ S, v i g ≤ v i x) →
    ∃ a : Fin m → Fin n, IsEFX v a

theorem main : H1 → H2 → type_of% @OMA.S_efx_existence_additive.main := by
  intro h₁ h₂ n m v hn hv
  exact Classical.byCases (h₁ n m v hn hv) (h₂ n m v hn hv)

end OMA.R_efx_existence_additive_R3
