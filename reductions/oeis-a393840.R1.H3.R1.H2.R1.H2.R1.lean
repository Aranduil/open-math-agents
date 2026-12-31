import OMAReductions.R_oeis_a393840_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a393840_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a393840

def H1 : Prop :=
  ∀ n m : ℕ, 600 < n → n ≤ 1200 → 13 < n → 1 < m → A046052 n = 2*m →
    (Nat.fermatNumber n).primeFactors.card + 1 = 2*m →
    (∃ p ∈ (Nat.fermatNumber n).primeFactors, p^2 ∣ Nat.fermatNumber n ∧ p^2 ∣ 2^(p-1)-1) →
    ∃ q ∈ (Nat.fermatNumber n).primeFactors, padicValNat 2 (q-1) ≠ A228845 n

def H2 : Prop :=
  ∀ n m : ℕ, 1200 < n → 13 < n → 1 < m → A046052 n = 2*m →
    (Nat.fermatNumber n).primeFactors.card + 1 = 2*m →
    (∃ p ∈ (Nat.fermatNumber n).primeFactors, p^2 ∣ Nat.fermatNumber n ∧ p^2 ∣ 2^(p-1)-1) →
    ∃ q ∈ (Nat.fermatNumber n).primeFactors, padicValNat 2 (q-1) ≠ A228845 n

theorem main : H1 → H2 → OMA.R_oeis_a393840_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n m hlo
  by_cases h : n ≤ 1200
  · exact h1 n m hlo h
  · exact h2 n m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a393840_R1_H3_R1_H2_R1_H2_R1
