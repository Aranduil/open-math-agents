import OMAReductions.R_OeisA219055_conjecture_2_R2_H2_R1_H1_R1

/-!
Bisect H1 at A = 75.
-/

namespace OMA.R_OeisA219055_conjecture_2_R2_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ A B : ℕ, A ≤ 75 → ∃ N : ℕ, ∀ n ≥ N, n%2=1 →
      ∃ p q : ℕ, q+6*B<p ∧ p.Prime ∧ (p+6*A).Prime ∧ q.Prime ∧
        (q+6*B).Prime ∧ n=p+2*(q+6*B)

def H2 : Prop :=
  ∀ A B : ℕ, 75 < A → A ≤ 150 → ∃ N : ℕ, ∀ n ≥ N, n%2=1 →
      ∃ p q : ℕ, q+6*B<p ∧ p.Prime ∧ (p+6*A).Prime ∧ q.Prime ∧
        (q+6*B).Prime ∧ n=p+2*(q+6*B)

theorem main : H1 → H2 → OMA.R_OeisA219055_conjecture_2_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 A B hhi
  by_cases h : A ≤ 75
  · exact h1 A B h
  · exact h2 A B (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA219055_conjecture_2_R2_H2_R1_H1_R1_H1_R1
