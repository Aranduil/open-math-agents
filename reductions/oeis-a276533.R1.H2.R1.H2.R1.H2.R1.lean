import OMAReductions.R_oeis_a276533_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 5200.
-/

namespace OMA.R_oeis_a276533_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a276533

def H1 : Prop :=
  ∀ n : ℕ, 2600 < n → n ≤ 5200 → ∃ p : ℕ, p.Prime ∧
      ((Finset.range (Nat.sqrt p + 1) ×ˢ
          Finset.range (Nat.sqrt p + 1) ×ˢ
          Finset.range (Nat.sqrt p + 1)).filter
        (fun t : ℕ × ℕ × ℕ =>
          t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 ≤ p ∧
          IsSquare (p - (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2)) ∧
          IsSquare (t.1 + 3 * t.2.1 + 5 * t.2.2))).card = n

def H2 : Prop :=
  ∀ n : ℕ, 5200 < n → ∃ p : ℕ, p.Prime ∧
      ((Finset.range (Nat.sqrt p + 1) ×ˢ
          Finset.range (Nat.sqrt p + 1) ×ˢ
          Finset.range (Nat.sqrt p + 1)).filter
        (fun t : ℕ × ℕ × ℕ =>
          t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 ≤ p ∧
          IsSquare (p - (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2)) ∧
          IsSquare (t.1 + 3 * t.2.1 + 5 * t.2.2))).card = n

theorem main : H1 → H2 → OMA.R_oeis_a276533_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 5200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a276533_R1_H2_R1_H2_R1_H2_R1
