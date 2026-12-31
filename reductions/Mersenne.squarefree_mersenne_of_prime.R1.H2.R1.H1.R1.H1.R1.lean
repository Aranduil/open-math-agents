import OMAReductions.R_Mersenne_squarefree_mersenne_of_prime_R1_H2_R1_H1_R1

/-!
Bisect H1 at q = 150.
-/

namespace OMA.R_Mersenne_squarefree_mersenne_of_prime_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ q p : ℕ, q ≤ 150 → q.Prime → p.Prime → p % 8 = 1 → ¬ p ^ 2 ∣ mersenne q

def H2 : Prop :=
  ∀ q p : ℕ, 150 < q → q ≤ 300 → q.Prime → p.Prime → p % 8 = 1 → ¬ p ^ 2 ∣ mersenne q

theorem main : H1 → H2 → OMA.R_Mersenne_squarefree_mersenne_of_prime_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 q p hhi
  by_cases h : q ≤ 150
  · exact h1 q p h
  · exact h2 q p (Nat.lt_of_not_ge h) hhi

end OMA.R_Mersenne_squarefree_mersenne_of_prime_R1_H2_R1_H1_R1_H1_R1
