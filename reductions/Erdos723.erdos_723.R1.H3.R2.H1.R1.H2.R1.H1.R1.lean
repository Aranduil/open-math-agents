import OMAReductions.R_Erdos723_erdos_723_R1_H3_R2_H1_R1_H2_R1

/-!
Bisect H1 band (312, 624] at n = 468.
-/

namespace OMA.R_Erdos723_erdos_723_R1_H3_R2_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 312 < n → n ≤ 468 → ¬ IsPrimePow n → (n % 4 = 0 ∨ n % 4 = 3) →
    ∀ B : Fin (n ^ 2) → Fin (n + 1) → Fin n,
      ¬ (∀ x y i j, i ≠ j → B x i = B y i → B x j = B y j → x = y)

def H2 : Prop :=
  ∀ n : ℕ, 468 < n → n ≤ 624 → ¬ IsPrimePow n → (n % 4 = 0 ∨ n % 4 = 3) →
    ∀ B : Fin (n ^ 2) → Fin (n + 1) → Fin n,
      ¬ (∀ x y i j, i ≠ j → B x i = B y i → B x j = B y j → x = y)

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_R1_H3_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 468
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos723_erdos_723_R1_H3_R2_H1_R1_H2_R1_H1_R1
