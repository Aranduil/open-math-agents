import OMAReductions.R_oeis_a381616_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1372.
-/

namespace OMA.R_oeis_a381616_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a381616

def H1 : Prop :=
  ∀ n : ℕ, 686 < n → n ≤ 1372 → ∃ t m : ℕ, 1 ≤ t ∧ ¬ (A t).Prime ∧ 1 < m ∧ ¬ m.Prime ∧ m ∉ build t ∧
      (∀ p ≤ m, p.Prime → p ∈ build t) ∧
      (∀ r < n, ∀ d ≤ t + r, 1 < d → ¬ d.Prime → d ∉ build t →
        ∃ i < min (d - r) t, ¬ Nat.Coprime d ((build t).getD i 0)) ∧
      (∀ i < min (m - n) t, Nat.Coprime m ((build t).getD i 0))

def H2 : Prop :=
  ∀ n : ℕ, 1372 < n → ∃ t m : ℕ, 1 ≤ t ∧ ¬ (A t).Prime ∧ 1 < m ∧ ¬ m.Prime ∧ m ∉ build t ∧
      (∀ p ≤ m, p.Prime → p ∈ build t) ∧
      (∀ r < n, ∀ d ≤ t + r, 1 < d → ¬ d.Prime → d ∉ build t →
        ∃ i < min (d - r) t, ¬ Nat.Coprime d ((build t).getD i 0)) ∧
      (∀ i < min (m - n) t, Nat.Coprime m ((build t).getD i 0))

theorem main : H1 → H2 → OMA.R_oeis_a381616_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1372
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a381616_R1_H2_R1_H2_R1_H2_R1
