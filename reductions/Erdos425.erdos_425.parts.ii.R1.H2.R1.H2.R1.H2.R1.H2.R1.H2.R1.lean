import OMAReductions.R_Erdos425_erdos_425_parts_ii_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at r = 1216.
-/

namespace OMA.R_Erdos425_erdos_425_parts_ii_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Erdos425
open Finset
open Classical in
open Filter
open SimpleGraph in
open Classical in
open Classical in
open Finset
open Finset Filter
open Filter
open Classical in
open Classical in
open Erdos425
open Erdos425
open Erdos425
open Erdos425

def H1 : Prop :=
  ∀ r : ℕ, 608 < r → r ≤ 1216 → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 n → Erdos425.RProductsDistinct r A →
    (∀ a ∈ A, n / 2 < a ∧
      (∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) ∧
      (¬ ∃ d : ℕ, d ∣ a ∧ (d : ℝ) ≤ 2 * (n : ℝ) ^ (((r : ℝ) - 1) / (2 * r)) ∧
        ((a / d : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) ∧
      ¬ ∃ f : ℕ, f ∣ a ∧ f ≤ 2 * Nat.sqrt n ∧ a / f ≤ 2 * Nat.sqrt n) →
    (A.card : ℝ) ≤ C * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))

open Erdos425

def H2 : Prop :=
  ∀ r : ℕ, 1216 < r → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 n → Erdos425.RProductsDistinct r A →
    (∀ a ∈ A, n / 2 < a ∧
      (∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) ∧
      (¬ ∃ d : ℕ, d ∣ a ∧ (d : ℝ) ≤ 2 * (n : ℝ) ^ (((r : ℝ) - 1) / (2 * r)) ∧
        ((a / d : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) ∧
      ¬ ∃ f : ℕ, f ∣ a ∧ f ≤ 2 * Nat.sqrt n ∧ a / f ≤ 2 * Nat.sqrt n) →
    (A.card : ℝ) ≤ C * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))

open Erdos425

theorem main : H1 → H2 → OMA.R_Erdos425_erdos_425_parts_ii_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 1216
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_Erdos425_erdos_425_parts_ii_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
