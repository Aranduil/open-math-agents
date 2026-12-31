import OMAReductions.R_oeis_a284641_R1_H3_R1

/-!
Bisect H1 band (14245912189077, 14245912190077] at n = 14245912189577.
-/

namespace OMA.R_oeis_a284641_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 14245912189077 < n → n ≤ 14245912189577 → ∃ b : Fin 12 → ℕ, (∀ i, ∃ k : ℕ, b i = k ^ 2 * (k + 1) ^ 2 / 4) ∧ ∑ i, b i = n

def H2 : Prop :=
  ∀ n : ℕ, 14245912189577 < n → n ≤ 14245912190077 → ∃ b : Fin 12 → ℕ, (∀ i, ∃ k : ℕ, b i = k ^ 2 * (k + 1) ^ 2 / 4) ∧ ∑ i, b i = n

theorem main : H1 → H2 → OMA.R_oeis_a284641_R1_H3_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 14245912189577
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a284641_R1_H3_R1_H1_R1
