import OMAReductions.R_mo_268590_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at N = 1200.
-/

namespace OMA.R_mo_268590_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_mo_268590

def H1 : Prop :=
  ∀ N b : ℕ, 600 < N → N ≤ 1200 → 2 ≤ b → 9 ≤ (Nat.digits b N).length →
    (∀ i < 3, Odd (Nat.digits (b + i) N).length) →
    (Nat.digits (b + 2) N).length + 2 ≤ (Nat.digits b N).length →
    b ^ ((Nat.digits b N).length - 1) < (b + 1) ^ ((Nat.digits b N).length - 2) →
    ¬ (∀ i < 4, NontrivPalindrome (b + i) N)

def H2 : Prop :=
  ∀ N b : ℕ, 1200 < N → 2 ≤ b → 9 ≤ (Nat.digits b N).length →
    (∀ i < 3, Odd (Nat.digits (b + i) N).length) →
    (Nat.digits (b + 2) N).length + 2 ≤ (Nat.digits b N).length →
    b ^ ((Nat.digits b N).length - 1) < (b + 1) ^ ((Nat.digits b N).length - 2) →
    ¬ (∀ i < 4, NontrivPalindrome (b + i) N)

theorem main : H1 → H2 → OMA.R_mo_268590_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 N b hlo
  by_cases h : N ≤ 1200
  · exact h1 N b hlo h
  · exact h2 N b (Nat.lt_of_not_ge h)

end OMA.R_mo_268590_R1_H2_R1_H2_R1_H2_R1_H2_R1
