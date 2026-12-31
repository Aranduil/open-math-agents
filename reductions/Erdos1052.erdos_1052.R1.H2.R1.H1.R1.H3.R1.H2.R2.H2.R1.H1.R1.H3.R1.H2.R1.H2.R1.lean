import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1

/-!
Refine H2 at t = 1200.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

open Polynomial Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

def H1 : Prop :=
  ∀ t : ℕ, 600 < t → t ≤ 1200 → ∃ J : ℕ, ∀ n a d m y : ℕ, Erdos1052.IsUnitaryPerfect n → a = padicValNat 2 n →
    (∀ p, p ∈ ({5,y} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    n.factorization 3 = 1 → a = d*m → a % 6 = 5 → d.Prime → d % 3 = 2 →
    ¬ d ∣ m → m % 6 = 1 → (∀ t : ℕ, t.Prime → t ∣ m → t % 3 = 1 ∧ 312 < t) →
    (d ≤ 23 → 313 ≤ m) →
    (∀ u : ℕ, u ∣ m → ∀ p : ℕ, p.Prime → p ≠ 3 → p ∣ 2^u+1 → p % 3 = 1) →
    y.Prime → y % 3 = 2 → 2*d+1 ≤ y → orderOf (2 : ZMod y) = 2*d → y ∣ 2^d+1 →
    Even (n.factorization 5) → Even (n.factorization y) →
    (6 ≤ n.factorization 5 → n.factorization 5 % 4 = 2 → d = 5 ∧ y = 11) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ ({5,y} : Finset ℕ) → p % 3 = 1) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ 5 ∣ 1+r^n.factorization r) →
    a.Coprime (2^a+1) →
    (∃ Q : ℕ, 2^a+1 = (2^d+1)*Q ∧ (2^d+1).Coprime Q ∧
      ∀ p : ℕ, p.Prime → p ∣ Q → p % 3 = 1) →
    Odd ((2^a+1).factorization y) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ r ≠ y ∧ n.factorization r = 1 ∧
      Odd ((r+1).factorization y) ∧ ∃ k : ℕ, k%6 = 4 ∧ r+1 = y*k ∧ 4*y ≤ r+1) →
    (d = 5 ∧ y = 11) →
    t.Prime → t%3=1 → 312<t → ¬t^J∣m

def H2 : Prop :=
  ∀ t : ℕ, 1200 < t → ∃ J : ℕ, ∀ n a d m y : ℕ, Erdos1052.IsUnitaryPerfect n → a = padicValNat 2 n →
    (∀ p, p ∈ ({5,y} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    n.factorization 3 = 1 → a = d*m → a % 6 = 5 → d.Prime → d % 3 = 2 →
    ¬ d ∣ m → m % 6 = 1 → (∀ t : ℕ, t.Prime → t ∣ m → t % 3 = 1 ∧ 312 < t) →
    (d ≤ 23 → 313 ≤ m) →
    (∀ u : ℕ, u ∣ m → ∀ p : ℕ, p.Prime → p ≠ 3 → p ∣ 2^u+1 → p % 3 = 1) →
    y.Prime → y % 3 = 2 → 2*d+1 ≤ y → orderOf (2 : ZMod y) = 2*d → y ∣ 2^d+1 →
    Even (n.factorization 5) → Even (n.factorization y) →
    (6 ≤ n.factorization 5 → n.factorization 5 % 4 = 2 → d = 5 ∧ y = 11) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ ({5,y} : Finset ℕ) → p % 3 = 1) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ 5 ∣ 1+r^n.factorization r) →
    a.Coprime (2^a+1) →
    (∃ Q : ℕ, 2^a+1 = (2^d+1)*Q ∧ (2^d+1).Coprime Q ∧
      ∀ p : ℕ, p.Prime → p ∣ Q → p % 3 = 1) →
    Odd ((2^a+1).factorization y) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ r ≠ y ∧ n.factorization r = 1 ∧
      Odd ((r+1).factorization y) ∧ ∃ k : ℕ, k%6 = 4 ∧ r+1 = y*k ∧ 4*y ≤ r+1) →
    (d = 5 ∧ y = 11) →
    t.Prime → t%3=1 → 312<t → ¬t^J∣m

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 t hlo
  by_cases h : t ≤ 1200
  · exact h1 t hlo h
  · exact h2 t (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
