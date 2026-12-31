import OMAReductions.R_mo_405593_R1_H2_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_mo_405593_R1_H2_R1_H2_R1_H1_R1

open Finset Polynomial

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → 7 ≤ n → Odd n → ∀ (a b : ℤ),
    1 < a → 1 < b → a * b = 2 * n + 1 → IsCoprime a b →
    ∀ d : ℕ, 2 ≤ d → 2 * d ≤ n * n →
    (∃ A : (ZMod 2)[X], A.Monic ∧ A.natDegree = d ∧ A.coeff 0 = (a : ZMod 2) ∧
      A ∣ ∑ i ∈ range (n + 1), X ^ (i * i)) →
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ ∀ A : (ZMod p)[X], A.Monic → A.natDegree = d →
      A.coeff 0 = (a : ZMod p) → ¬ A ∣ ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), X ^ (i * j)

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → 7 ≤ n → Odd n → ∀ (a b : ℤ),
    1 < a → 1 < b → a * b = 2 * n + 1 → IsCoprime a b →
    ∀ d : ℕ, 2 ≤ d → 2 * d ≤ n * n →
    (∃ A : (ZMod 2)[X], A.Monic ∧ A.natDegree = d ∧ A.coeff 0 = (a : ZMod 2) ∧
      A ∣ ∑ i ∈ range (n + 1), X ^ (i * i)) →
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ ∀ A : (ZMod p)[X], A.Monic → A.natDegree = d →
      A.coeff 0 = (a : ZMod p) → ¬ A ∣ ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), X ^ (i * j)

theorem main : H1 → H2 → OMA.R_mo_405593_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_405593_R1_H2_R1_H2_R1_H1_R1
