import OMAReductions.R_oeis_a198245_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1380.
-/

namespace OMA.R_oeis_a198245_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a198245
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, 690 < n → n ≤ 1380 → Odd n →
    (∑ j ∈ (Finset.Icc 1 (n / 4)).filter (fun j => j.Coprime n),
      ((j : ZMod n)⁻¹) ^ 2) = 0 →
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ n ∧ (p : ℤ) ∣ eulerE ((p - 3) / 2)

def H2 : Prop :=
  ∀ n : ℕ, 1380 < n → Odd n →
    (∑ j ∈ (Finset.Icc 1 (n / 4)).filter (fun j => j.Coprime n),
      ((j : ZMod n)⁻¹) ^ 2) = 0 →
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ n ∧ (p : ℤ) ∣ eulerE ((p - 3) / 2)

theorem main : H1 → H2 → OMA.R_oeis_a198245_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1380
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a198245_R1_H1_R1_H2_R1_H2_R1
