import OMAReductions.R_oeis_a333512_R1_H1_R1_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_oeis_a333512_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n b : ℕ, n ≤ 150 → n.Prime → 6 ≤ b → (b + 3)^4 ≤ n → n < b^5 →
    ¬ ∀ i < 4, ∃ a c m : ℕ,
      0 < a ∧ a < b + i ∧ c < b + i ∧ m < b + i ∧
        n = a * ((b + i)^4 + 1) + c * ((b + i)^3 + (b + i)) + m * (b + i)^2

def H2 : Prop :=
  ∀ n b : ℕ, 150 < n → n ≤ 300 → n.Prime → 6 ≤ b → (b + 3)^4 ≤ n → n < b^5 →
    ¬ ∀ i < 4, ∃ a c m : ℕ,
      0 < a ∧ a < b + i ∧ c < b + i ∧ m < b + i ∧
        n = a * ((b + i)^4 + 1) + c * ((b + i)^3 + (b + i)) + m * (b + i)^2

theorem main : H1 → H2 → OMA.R_oeis_a333512_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n b hhi
  by_cases h : n ≤ 150
  · exact h1 n b h
  · exact h2 n b (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a333512_R1_H1_R1_H1_R1_H1_R1
