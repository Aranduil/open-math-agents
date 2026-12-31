import OMAReductions.R_OeisA250131_conjecture_1_R2_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at x = 1204.
-/

namespace OMA.R_OeisA250131_conjecture_1_R2_H2_R1_H2_R1_H2_R1_H2_R1

open OeisA250131

def H1 : Prop :=
  ∀ x : ℕ, 602 < x → x ≤ 1204 → ¬ x.Prime → 42359 ≤ x.minFac → (∃ m : ℕ, 1 ≤ m ∧ a m = x) →
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ (∃ j : ℕ, 1 ≤ j ∧ a j = p) ∧
      sInf {j : ℕ | 1 ≤ j ∧ a j = p} < sInf {m : ℕ | 1 ≤ m ∧ a m = x}

def H2 : Prop :=
  ∀ x : ℕ, 1204 < x → ¬ x.Prime → 42359 ≤ x.minFac → (∃ m : ℕ, 1 ≤ m ∧ a m = x) →
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ (∃ j : ℕ, 1 ≤ j ∧ a j = p) ∧
      sInf {j : ℕ | 1 ≤ j ∧ a j = p} < sInf {m : ℕ | 1 ≤ m ∧ a m = x}

theorem main : H1 → H2 → OMA.R_OeisA250131_conjecture_1_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 x hlo
  by_cases h : x ≤ 1204
  · exact h1 x hlo h
  · exact h2 x (Nat.lt_of_not_ge h)

end OMA.R_OeisA250131_conjecture_1_R2_H2_R1_H2_R1_H2_R1_H2_R1
