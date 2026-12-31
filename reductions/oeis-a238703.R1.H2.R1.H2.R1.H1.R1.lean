import OMAReductions.R_oeis_a238703_R1_H2_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_oeis_a238703_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n m : ℕ, n ≤ 150 → 3 ≤ m → m < n → m.Coprime n → ¬ n.Prime →
    11 < n / m → ¬ (n / m).Prime →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (k * n / m)

def H2 : Prop :=
  ∀ n m : ℕ, 150 < n → n ≤ 300 → 3 ≤ m → m < n → m.Coprime n → ¬ n.Prime →
    11 < n / m → ¬ (n / m).Prime →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (k * n / m)

theorem main : H1 → H2 → OMA.R_oeis_a238703_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n m hhi
  by_cases h : n ≤ 150
  · exact h1 n m h
  · exact h2 n m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a238703_R1_H2_R1_H2_R1_H1_R1
