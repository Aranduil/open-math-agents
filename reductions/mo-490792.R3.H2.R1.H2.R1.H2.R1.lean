import OMAReductions.R_mo_490792_R3_H2_R1_H2_R1

/-!
Refine H2 at n = 10000.
-/

namespace OMA.R_mo_490792_R3_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 5000 < n → n ≤ 10000 → 7 ∣ n →
    (n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 4) →
    (n % 24 = 7 ∨ n % 24 = 11 ∨ n % 24 = 13 ∨ n % 24 = 17) →
    let P := n^6 + 6^n
    let x := (6 : ZMod P)^(P / 24)
    let y := (7 : ZMod P)^(P / 4)
    (∀ q : ℕ, q.Prime → q ∣ P → q % 24 = 1 ∧ ¬ 7 ∣ orderOf (6 : ZMod q)) →
    y^2 ≠ -1 ∨ (x ≠ y ∧ x ≠ -y)

def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → 7 ∣ n →
    (n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 4) →
    (n % 24 = 7 ∨ n % 24 = 11 ∨ n % 24 = 13 ∨ n % 24 = 17) →
    let P := n^6 + 6^n
    let x := (6 : ZMod P)^(P / 24)
    let y := (7 : ZMod P)^(P / 4)
    (∀ q : ℕ, q.Prime → q ∣ P → q % 24 = 1 ∧ ¬ 7 ∣ orderOf (6 : ZMod q)) →
    y^2 ≠ -1 ∨ (x ≠ y ∧ x ≠ -y)

theorem main : H1 → H2 → OMA.R_mo_490792_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 10000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_490792_R3_H2_R1_H2_R1_H2_R1
