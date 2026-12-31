import OMAReductions.R_mo_268590_R2_H2_R1_H2_R1

/-!
Bisect H1 at N = 150.
-/

namespace OMA.R_mo_268590_R2_H2_R1_H2_R1_H1_R1

open OMA.S_mo_268590

def H1 : Prop :=
  ∀ N b : ℕ, N ≤ 150 → 2 ≤ b →
    (Nat.digits (b + 3) N).length < (Nat.digits b N).length →
    b < 3 * ((Nat.digits b N).length - 1) →
    (Nat.digits (b + 2) N).length < (Nat.digits b N).length →
    (Nat.digits b N).length ≠ 9 →
    ¬ (∀ i < 4, NontrivPalindrome (b + i) N)

def H2 : Prop :=
  ∀ N b : ℕ, 150 < N → N ≤ 300 → 2 ≤ b →
    (Nat.digits (b + 3) N).length < (Nat.digits b N).length →
    b < 3 * ((Nat.digits b N).length - 1) →
    (Nat.digits (b + 2) N).length < (Nat.digits b N).length →
    (Nat.digits b N).length ≠ 9 →
    ¬ (∀ i < 4, NontrivPalindrome (b + i) N)

theorem main : H1 → H2 → OMA.R_mo_268590_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 N b hhi
  by_cases h : N ≤ 150
  · exact h1 N b h
  · exact h2 N b (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_268590_R2_H2_R1_H2_R1_H1_R1
