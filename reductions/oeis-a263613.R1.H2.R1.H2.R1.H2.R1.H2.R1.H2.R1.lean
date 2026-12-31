import OMAReductions.R_oeis_a263613_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at r = 1200.
-/

namespace OMA.R_oeis_a263613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a263613

def H1 : Prop :=
  ∀ r n m : ℕ, 600 < r → r ≤ 1200 → (Nat.digits 4 r).length = n → IsBase4Palindrome r →
    21 < n → 5 ≤ m → 3*m < n → 4*m+2 < n →
    r%4^(m+1)+1 = 3*4^m →
    (∀ a ∈ (Nat.digits 4 r).take (2*m), 2 ≤ a) →
    r%4^(2*m+1) = r%4^(2*m)+4^(2*m)*2 →
    r^3%4^(2*m+1) = r^3%4^(2*m)+4^(2*m) →
    Nat.ofDigits 4 (Nat.digitsAppend 4 n (r^3%4^n)).reverse ≠ r^3/(4^n)^2

def H2 : Prop :=
  ∀ r n m : ℕ, 1200 < r → (Nat.digits 4 r).length = n → IsBase4Palindrome r →
    21 < n → 5 ≤ m → 3*m < n → 4*m+2 < n →
    r%4^(m+1)+1 = 3*4^m →
    (∀ a ∈ (Nat.digits 4 r).take (2*m), 2 ≤ a) →
    r%4^(2*m+1) = r%4^(2*m)+4^(2*m)*2 →
    r^3%4^(2*m+1) = r^3%4^(2*m)+4^(2*m) →
    Nat.ofDigits 4 (Nat.digitsAppend 4 n (r^3%4^n)).reverse ≠ r^3/(4^n)^2

theorem main : H1 → H2 → OMA.R_oeis_a263613_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 r n m hlo
  by_cases h : r ≤ 1200
  · exact h1 r n m hlo h
  · exact h2 r n m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a263613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
