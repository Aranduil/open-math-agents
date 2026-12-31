import OMAReductions.R_oeis_a144247_R1_H1_R1

/-!
The last digit is one, so a palindrome must also begin with one.
Multiplication by 11^12 shifts a leading-one interval into a leading
digit greater than one after increasing the decimal exponent by 12.
-/

namespace OMA.R_oeis_a144247_R1_H1_R1_H2_R2

def H1 : Prop :=
  (∀ k : ℕ, 2 ≤ k → 2*10^(Nat.log 10 (11^k-10)) ≤ 11^k-10 →
    (Nat.digits 10 (11^k-10)).reverse ≠ Nat.digits 10 (11^k-10)) ∧
  ∀ k : ℕ, 2 ≤ k → (Nat.digits 10 (11^k-10)).reverse = Nat.digits 10 (11^k-10) →
    (Nat.digits 10 (11^(k+12)-10)).reverse ≠ Nat.digits 10 (11^(k+12)-10)

def H2 : Prop :=
  ∀ k : ℕ, 40 < k → Odd k → (11^k-10).Prime →
    Odd (Nat.digits 10 (11^k-10)).length → 11^k-10 < 2*10^(Nat.log 10 (11^k-10)) →
    (Nat.digits 10 (11^k-10)).reverse ≠ Nat.digits 10 (11^k-10)

theorem main : H1 → H2 → OMA.R_oeis_a144247_R1_H1_R1.H2 := by
  intro h1 h2 k hk ho hp hl
  rcases lt_or_ge (11^k-10) (2*10^(Nat.log 10 (11^k-10))) with h | h
  · exact h2 k hk ho hp hl h
  · exact h1.1 k (by omega) h

end OMA.R_oeis_a144247_R1_H1_R1_H2_R2
