import OMAReductions.R_oeis_a387947_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1600.
-/

namespace OMA.R_oeis_a387947_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, 800 < n → n ≤ 1600 → ¬n.Prime →
    (∀ p : ℕ, p.Prime → 2 < p → n ≠ p^2) →
    (∀ p : ℕ, p.Prime → 2 < p → n ≠ 2*p) →
    ((range (n+1)).filter Nat.Prime).card ≤
      ((range n).image (fun x : ℕ ↦ x^2 % n)).card →
    ∃ r s a b : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r ≤ n ∧
      a * b = n ∧ a ∣ r - s ∧ b ∣ r + s - 2

def H2 : Prop :=
  ∀ n : ℕ, 1600 < n → ¬n.Prime →
    (∀ p : ℕ, p.Prime → 2 < p → n ≠ p^2) →
    (∀ p : ℕ, p.Prime → 2 < p → n ≠ 2*p) →
    ((range (n+1)).filter Nat.Prime).card ≤
      ((range n).image (fun x : ℕ ↦ x^2 % n)).card →
    ∃ r s a b : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r ≤ n ∧
      a * b = n ∧ a ∣ r - s ∧ b ∣ r + s - 2

theorem main : H1 → H2 → OMA.R_oeis_a387947_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a387947_R1_H2_R1_H2_R1_H2_R1_H2_R1
