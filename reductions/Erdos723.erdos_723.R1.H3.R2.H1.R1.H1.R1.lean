import OMAReductions.R_Erdos723_erdos_723_R1_H3_R2_H1_R1

/-!
Bisect H1 band [12, 312] at n = 162.
-/

namespace OMA.R_Erdos723_erdos_723_R1_H3_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 12 ≤ n → n ≤ 162 → ¬ IsPrimePow n → (n % 4 = 0 ∨ n % 4 = 3) →
    ∀ B : Fin (n ^ 2) → Fin (n + 1) → Fin n,
      ¬ (∀ x y i j, i ≠ j → B x i = B y i → B x j = B y j → x = y)

def H2 : Prop :=
  ∀ n : ℕ, 162 < n → n ≤ 312 → ¬ IsPrimePow n → (n % 4 = 0 ∨ n % 4 = 3) →
    ∀ B : Fin (n ^ 2) → Fin (n + 1) → Fin n,
      ¬ (∀ x y i j, i ≠ j → B x i = B y i → B x j = B y j → x = y)

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_R1_H3_R2_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 162
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos723_erdos_723_R1_H3_R2_H1_R1_H1_R1
