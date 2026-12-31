import OMAReductions.R_oeis_a352627_R2_H3_R1_H2_R1

/-!
Refine H2 at n = 4001200.
-/

namespace OMA.R_oeis_a352627_R2_H3_R1_H2_R1_H2_R1

open Nat
open Nat
open Nat
open Nat
open Nat

def H1 : Prop :=
  ∀ n : ℕ, 2000600 < n → n ≤ 4001200 → n % 4 = 3 →
    (∀ t : ℕ, 1 < t → ¬ t^4 ∣ n) →
    (∀ c d : ℕ, c≤8 → d≤8 →
      ∃ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors,
        (p%8=5 ∨ p%8=7) ∧ ¬ Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2)))) →
    ∃ c d : ℕ, c^4+4*d^4+c^2*d^2≤ n ∧
      (∀ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors,
        p%8=5 ∨ p%8=7 → Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2))))

open Nat

def H2 : Prop :=
  ∀ n : ℕ, 4001200 < n → n % 4 = 3 →
    (∀ t : ℕ, 1 < t → ¬ t^4 ∣ n) →
    (∀ c d : ℕ, c≤8 → d≤8 →
      ∃ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors,
        (p%8=5 ∨ p%8=7) ∧ ¬ Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2)))) →
    ∃ c d : ℕ, c^4+4*d^4+c^2*d^2≤ n ∧
      (∀ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors,
        p%8=5 ∨ p%8=7 → Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2))))

open Nat

theorem main : H1 → H2 → OMA.R_oeis_a352627_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 4001200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a352627_R2_H3_R1_H2_R1_H2_R1
