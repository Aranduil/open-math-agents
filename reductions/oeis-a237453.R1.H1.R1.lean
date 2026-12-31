import OMAReductions.R_oeis_a237453_R1

/-!
For a fixed witness p, Dirichlet's theorem gives the exact criterion
for an arithmetic progression of indices to contain infinitely many
indices with that witness. In particular p = 2 gives the linear
subfamily where 2*n + 1 is prime.
-/

namespace OMA.R_oeis_a237453_R1_H1_R1

open OMA.S_oeis_a237453

def H1 : Prop :=
  (∀ n : ℕ, 4 < n → (2*n+1).Prime → 0 < a n) ∧
  ∀ p m r : ℕ, p.Prime → 0 < m →
    (Set.Infinite {n : ℕ | n ≡ r [MOD m] ∧ P n p} ↔ (p*r + p.primeCounting).Coprime m)

def H2 : Prop :=
  ∀ n : ℕ, 4 < n → ¬ (2*n+1).Prime → 0 < a n

theorem main : H1 → H2 → OMA.R_oeis_a237453_R1.H1 := by
  intro h1 h2 n hn
  by_cases hp : (2*n+1).Prime
  · exact h1.1 n hn hp
  · exact h2 n hn hp

end OMA.R_oeis_a237453_R1_H1_R1
