import OMAReductions.R_oeis_a381616_R1_H2_R1

/-!
Bisect H1 band (43, 343] at n = 193.
-/

namespace OMA.R_oeis_a381616_R1_H2_R1_H1_R1

open OMA.S_oeis_a381616

def H1 : Prop :=
  ∀ n : ℕ, 43 < n → n ≤ 193 → ∃ t m : ℕ, 1 ≤ t ∧ ¬ (A t).Prime ∧ 1 < m ∧ ¬ m.Prime ∧ m ∉ build t ∧
      (∀ p ≤ m, p.Prime → p ∈ build t) ∧
      (∀ r < n, ∀ d ≤ t + r, 1 < d → ¬ d.Prime → d ∉ build t →
        ∃ i < min (d - r) t, ¬ Nat.Coprime d ((build t).getD i 0)) ∧
      (∀ i < min (m - n) t, Nat.Coprime m ((build t).getD i 0))

def H2 : Prop :=
  ∀ n : ℕ, 193 < n → n ≤ 343 → ∃ t m : ℕ, 1 ≤ t ∧ ¬ (A t).Prime ∧ 1 < m ∧ ¬ m.Prime ∧ m ∉ build t ∧
      (∀ p ≤ m, p.Prime → p ∈ build t) ∧
      (∀ r < n, ∀ d ≤ t + r, 1 < d → ¬ d.Prime → d ∉ build t →
        ∃ i < min (d - r) t, ¬ Nat.Coprime d ((build t).getD i 0)) ∧
      (∀ i < min (m - n) t, Nat.Coprime m ((build t).getD i 0))

theorem main : H1 → H2 → OMA.R_oeis_a381616_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 193
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a381616_R1_H2_R1_H1_R1
