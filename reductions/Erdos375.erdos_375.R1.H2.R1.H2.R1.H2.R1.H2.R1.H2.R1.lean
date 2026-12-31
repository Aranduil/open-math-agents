import OMAReductions.R_Erdos375_erdos_375_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_Erdos375_erdos_375_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → ∀ k, k*k ≤ n → n < (Icc 1 (k-1)).lcm id →
    (∀ i < k, ¬(n+i+1).Prime) → ∀ a D : ℕ, a+D<k → ∀ P : Finset ℕ,
    3 < P.card → (∀ p ∈ P, p.Prime ∧ p≤D) →
    (∃ j ∈ Icc a (a+D), n+j+1 ∣ ∏ p ∈ P, p^(Nat.log p D)) →
    (∀ p ∈ P, ∀ h : ℕ, 3 ≤ h → (n+(a+D)+1)^h < p*(n+a+1)^h →
      (h+P.card).choose h ≤
        ((Icc 1 ((n+(a+D)+1)^h)).filter (fun v => v.primeFactors ⊆ P.erase p)).card) →
    ((Icc a (a+D)).filter (fun j => (n+j+1).primeFactors ⊆ P)).card ≤ P.card

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → ∀ k, k*k ≤ n → n < (Icc 1 (k-1)).lcm id →
    (∀ i < k, ¬(n+i+1).Prime) → ∀ a D : ℕ, a+D<k → ∀ P : Finset ℕ,
    3 < P.card → (∀ p ∈ P, p.Prime ∧ p≤D) →
    (∃ j ∈ Icc a (a+D), n+j+1 ∣ ∏ p ∈ P, p^(Nat.log p D)) →
    (∀ p ∈ P, ∀ h : ℕ, 3 ≤ h → (n+(a+D)+1)^h < p*(n+a+1)^h →
      (h+P.card).choose h ≤
        ((Icc 1 ((n+(a+D)+1)^h)).filter (fun v => v.primeFactors ⊆ P.erase p)).card) →
    ((Icc a (a+D)).filter (fun j => (n+j+1).primeFactors ⊆ P)).card ≤ P.card

theorem main : H1 → H2 → OMA.R_Erdos375_erdos_375_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos375_erdos_375_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
