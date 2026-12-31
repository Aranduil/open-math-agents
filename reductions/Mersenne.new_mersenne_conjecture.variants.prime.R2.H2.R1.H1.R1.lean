import OMAReductions.R_Mersenne_new_mersenne_conjecture_variants_prime_R2_H2_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 150 → p.Prime → Odd p → 23 < p →
    (((mersenne p).Prime ∧ Mersenne.Nat.GivesWagstaffPrime p) ∨
     ((mersenne p).Prime ∧ Mersenne.Nat.IsSpecialForm p) ∨
     (Mersenne.Nat.GivesWagstaffPrime p ∧ Mersenne.Nat.IsSpecialForm p)) →
    (mersenne p).Prime ∧ Mersenne.Nat.GivesWagstaffPrime p ∧ Mersenne.Nat.IsSpecialForm p

def H2 : Prop :=
  ∀ p : ℕ, 150 < p → p ≤ 300 → p.Prime → Odd p → 23 < p →
    (((mersenne p).Prime ∧ Mersenne.Nat.GivesWagstaffPrime p) ∨
     ((mersenne p).Prime ∧ Mersenne.Nat.IsSpecialForm p) ∨
     (Mersenne.Nat.GivesWagstaffPrime p ∧ Mersenne.Nat.IsSpecialForm p)) →
    (mersenne p).Prime ∧ Mersenne.Nat.GivesWagstaffPrime p ∧ Mersenne.Nat.IsSpecialForm p

theorem main : H1 → H2 → OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R2_H2_R1.H1 := by
  intro h1 h2 p hhi
  by_cases h : p ≤ 150
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R2_H2_R1_H1_R1
