import OMAReductions.R_oeis_a174926_R1

/-!
Powers of ten spaced by the Euler totient of a coprime modulus
allow binary decimal padding to realize any residue. Appending a
final 1 avoids both prime factors of ten.
-/

namespace OMA.R_oeis_a174926_R1_H2_R2

open OMA.S_oeis_a174926

def H1 : Prop :=
  (∀ n : ℕ, hasSquareEmbedding (10*n^2+1) n) ∧
  ∀ n m r B : ℕ, 0 < m → Nat.Coprime 10 m →
    ∃ x : ℕ, B < x ∧ hasSquareEmbedding x n ∧ x%10=1 ∧ x ≡ r [MOD m]

def H2 : Prop :=
  ∀ n : ℕ, 5 < n → ¬ (10*n^2+1).Prime → ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p n

theorem main : H1 → H2 → OMA.R_oeis_a174926_R1.H2 := by
  intro h1 h2 n hn
  by_cases hp : (10*n^2+1).Prime
  · exact ⟨10*n^2+1,hp,h1.1 n⟩
  · exact h2 n hn hp

end OMA.R_oeis_a174926_R1_H2_R2
