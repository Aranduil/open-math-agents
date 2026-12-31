import OMAReductions.R_oeis_a059958_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_oeis_a059958_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1

open Finset
open Finset
open Finset
open Finset OMA.S_oeis_a059958
open Finset OMA.S_oeis_a059958
open Finset OMA.S_oeis_a059958

def H1 : Prop :=
  ∀ n m : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → 35 ≤ n → 567969628457303709 < m →
    n + 1 ≤ (m * (m + 1)).primeFactors.card →
    (∀ (k q : ℕ) (T B : Finset ℕ), 2 ≤ k → T.card = k → k + B.card = n →
      (∀ p ∈ T, p.Prime) → (∀ p ∈ B, p.Prime) → Disjoint T B →
      (∏ p ∈ B, (p - 1)) ≤ k → m * (m + 1) = (∏ p ∈ T, p) * q →
      (k / (∏ p ∈ B, (p - 1))) * q ≤ m) →
    ∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card = n ∧
      (∀ p ∈ S, p.Prime) ∧ (∏ p ∈ S, p) ∣ r * (r + 1)

def H2 : Prop :=
  ∀ n m : ℕ, 300 < n → n ≤ 300 → 35 ≤ n → 567969628457303709 < m →
    n + 1 ≤ (m * (m + 1)).primeFactors.card →
    (∀ (k q : ℕ) (T B : Finset ℕ), 2 ≤ k → T.card = k → k + B.card = n →
      (∀ p ∈ T, p.Prime) → (∀ p ∈ B, p.Prime) → Disjoint T B →
      (∏ p ∈ B, (p - 1)) ≤ k → m * (m + 1) = (∏ p ∈ T, p) * q →
      (k / (∏ p ∈ B, (p - 1))) * q ≤ m) →
    ∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card = n ∧
      (∀ p ∈ S, p.Prime) ∧ (∏ p ∈ S, p) ∣ r * (r + 1)

theorem main : H1 → H2 → OMA.R_oeis_a059958_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n m hlo
  by_cases h : n ≤ 300
  · exact h1 n m hlo h
  · exact h2 n m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a059958_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
