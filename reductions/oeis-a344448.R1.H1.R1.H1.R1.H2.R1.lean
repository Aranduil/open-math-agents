import OMAReductions.R_oeis_a344448_R1_H1_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_oeis_a344448_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a344448

def H1 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → Set.Infinite
    {p : ℕ | p.Prime ∧ p % 3 = 2 ∧
      ∀ q : ℕ, q.Prime → q ≡ 1 [MOD 3 ^ (k + 1)] →
        q ∣ p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1 →
        p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1 < q ^ 3}

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 300 → Set.Infinite
    {p : ℕ | p.Prime ∧ p % 3 = 2 ∧
      ∀ q : ℕ, q.Prime → q ≡ 1 [MOD 3 ^ (k + 1)] →
        q ∣ p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1 →
        p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1 < q ^ 3}

theorem main : H1 → H2 → OMA.R_oeis_a344448_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 300
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a344448_R1_H1_R1_H1_R1_H2_R1
