import OMAReductions.R_oeis_a393840_R1_H3_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_oeis_a393840_R1_H3_R1_H1_R1_H1_R1

open OMA.S_oeis_a393840

def H1 : Prop :=
  ∀ n m : ℕ, n ≤ 75 → 13 < n → 1 < m → A046052 n = 2*m →
    (Nat.fermatNumber n).primeFactors.card + 1 = 2*m →
    (∃ p ∈ (Nat.fermatNumber n).primeFactors, p^2 ∣ Nat.fermatNumber n ∧ p^2 ∣ 2^(p-1)-1) →
    ∃ q ∈ (Nat.fermatNumber n).primeFactors, padicValNat 2 (q-1) ≠ A228845 n

def H2 : Prop :=
  ∀ n m : ℕ, 75 < n → n ≤ 150 → 13 < n → 1 < m → A046052 n = 2*m →
    (Nat.fermatNumber n).primeFactors.card + 1 = 2*m →
    (∃ p ∈ (Nat.fermatNumber n).primeFactors, p^2 ∣ Nat.fermatNumber n ∧ p^2 ∣ 2^(p-1)-1) →
    ∃ q ∈ (Nat.fermatNumber n).primeFactors, padicValNat 2 (q-1) ≠ A228845 n

theorem main : H1 → H2 → OMA.R_oeis_a393840_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 n m hhi
  by_cases h : n ≤ 75
  · exact h1 n m h
  · exact h2 n m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a393840_R1_H3_R1_H1_R1_H1_R1
