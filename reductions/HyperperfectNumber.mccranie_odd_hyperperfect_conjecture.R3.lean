import FormalConjectures.Wikipedia.HyperperfectNumber

/-!
Splits McCranie's odd hyperperfect conjecture according to the residue of the odd parameter `k`
modulo `4` (`k % 4 = 1` vs `k % 4 = 3`).
-/

namespace OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R3

open HyperperfectNumber

/-- Odd parameters `k ≡ 1 [MOD 4]` with `1 < k`. -/
def H1 : Prop :=
  ∀ {k n : ℕ}, k % 4 = 1 → 1 < k → IsHyperperfect k n →
    ((3 * k + 1) / 2).Prime ∧ (3 * k + 4).Prime ∧ n = ((3 * k + 1) / 2) ^ 2 * (3 * k + 4)

/-- Odd parameters `k ≡ 3 [MOD 4]` with `1 < k`. -/
def H2 : Prop :=
  ∀ {k n : ℕ}, k % 4 = 3 → 1 < k → IsHyperperfect k n →
    ((3 * k + 1) / 2).Prime ∧ (3 * k + 4).Prime ∧ n = ((3 * k + 1) / 2) ^ 2 * (3 * k + 4)

theorem main : H1 → H2 → type_of% @HyperperfectNumber.mccranie_odd_hyperperfect_conjecture := by
  intro h1 h2 k n hk_odd hk hn
  obtain ⟨m, rfl⟩ := hk_odd
  have hmod : (2 * m + 1) % 4 = 1 ∨ (2 * m + 1) % 4 = 3 := by omega
  rcases hmod with h1m | h3m
  · exact h1 h1m hk hn
  · exact h2 h3m hk hn

end OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R3
