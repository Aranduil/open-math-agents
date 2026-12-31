import OMAStatements.S_mo_123863_c2

/-!
# Reduction of pure fields Q(2^{1/n}) with class number > 1

Rules out n = 1 (since K 1 = Q has ring of integers Z, a PID) and records
the defining identity (2^{1/n})^n = 2 for the generator when n >= 2.
-/

namespace OMA.R_mo_123863_c2_R1

open OMA.S_mo_123863_c2

def H1 : Prop := IsPrincipalIdealRing (NumberField.RingOfIntegers (K 1))

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ((2 : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ^ n = 2

def H3 : Prop :=
  IsPrincipalIdealRing (NumberField.RingOfIntegers (K 1)) →
  (∀ n : ℕ, 1 ≤ n → ((2 : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ^ n = 2) →
  ∃ n : ℕ, 2 ≤ n ∧ ¬ IsPrincipalIdealRing (NumberField.RingOfIntegers (K n))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_123863_c2.main := by
  intro h1 h2 h3
  obtain ⟨n, hn, hnp⟩ := h3 h1 h2
  exact ⟨n, by omega, hnp⟩

end OMA.R_mo_123863_c2_R1
