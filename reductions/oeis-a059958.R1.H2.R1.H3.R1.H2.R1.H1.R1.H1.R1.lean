import OMAReductions.R_oeis_a059958_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_oeis_a059958_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1

open Finset
open Finset
open Finset
open Finset OMA.S_oeis_a059958
open Finset OMA.S_oeis_a059958
open Finset OMA.S_oeis_a059958

def H1 : Prop :=
  ∀ n m : ℕ, n ≤ 75 → 35 ≤ n → 567969628457303709 < m →
    n + 1 ≤ (m * (m + 1)).primeFactors.card →
    (∀ (k q : ℕ) (T B : Finset ℕ), 2 ≤ k → T.card = k → k + B.card = n →
      (∀ p ∈ T, p.Prime) → (∀ p ∈ B, p.Prime) → Disjoint T B →
      (∏ p ∈ B, (p - 1)) ≤ k → m * (m + 1) = (∏ p ∈ T, p) * q →
      (k / (∏ p ∈ B, (p - 1))) * q ≤ m) →
    ∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card = n ∧
      (∀ p ∈ S, p.Prime) ∧ (∏ p ∈ S, p) ∣ r * (r + 1)

def H2 : Prop :=
  ∀ n m : ℕ, 75 < n → n ≤ 150 → 35 ≤ n → 567969628457303709 < m →
    n + 1 ≤ (m * (m + 1)).primeFactors.card →
    (∀ (k q : ℕ) (T B : Finset ℕ), 2 ≤ k → T.card = k → k + B.card = n →
      (∀ p ∈ T, p.Prime) → (∀ p ∈ B, p.Prime) → Disjoint T B →
      (∏ p ∈ B, (p - 1)) ≤ k → m * (m + 1) = (∏ p ∈ T, p) * q →
      (k / (∏ p ∈ B, (p - 1))) * q ≤ m) →
    ∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card = n ∧
      (∀ p ∈ S, p.Prime) ∧ (∏ p ∈ S, p) ∣ r * (r + 1)

theorem main : H1 → H2 → OMA.R_oeis_a059958_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n m hhi
  by_cases h : n ≤ 75
  · exact h1 n m h
  · exact h2 n m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a059958_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
