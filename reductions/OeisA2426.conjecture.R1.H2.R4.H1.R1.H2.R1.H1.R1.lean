import OMAReductions.R_OeisA2426_conjecture_R1_H2_R4_H1_R1_H2_R1

/-!
Bisect H1 band (303, 606] at n = 454.
-/

namespace OMA.R_OeisA2426_conjecture_R1_H2_R4_H1_R1_H2_R1_H1_R1

open Polynomial Finset OeisA2426

def H1 : Prop :=
  ∀ n : ℕ, 303 < n → n ≤ 454 → ¬ n.Prime → 3 ∣ n → 2 ∉ Nat.digits 3 n →
    3 ∣ ((Nat.digits 3 n).zip (Nat.digits 3 n).tail).count (0,1) →
    (∀ p : ℕ, p.Prime → p ∣ n → ((Nat.digits p n).map a).prod ≡ 1 [MOD p]) →
    ¬ a n ≡ 1 [MOD n^2]

def H2 : Prop :=
  ∀ n : ℕ, 454 < n → n ≤ 606 → ¬ n.Prime → 3 ∣ n → 2 ∉ Nat.digits 3 n →
    3 ∣ ((Nat.digits 3 n).zip (Nat.digits 3 n).tail).count (0,1) →
    (∀ p : ℕ, p.Prime → p ∣ n → ((Nat.digits p n).map a).prod ≡ 1 [MOD p]) →
    ¬ a n ≡ 1 [MOD n^2]

theorem main : H1 → H2 → OMA.R_OeisA2426_conjecture_R1_H2_R4_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 454
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA2426_conjecture_R1_H2_R4_H1_R1_H2_R1_H1_R1
