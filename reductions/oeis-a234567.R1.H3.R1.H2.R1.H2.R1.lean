import OMAReductions.R_oeis_a234567_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 14000.
-/

namespace OMA.R_oeis_a234567_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 7000 < n → n ≤ 14000 → ∃ k m p : ℕ, 0 < k ∧ 3 ≤ m ∧ k + m = n ∧
      p = Nat.totient k + Nat.totient m / 2 + 1 ∧
      p.Prime ∧ (OMA.S_oeis_a234567.P (p - 1)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 14000 < n → ∃ k m p : ℕ, 0 < k ∧ 3 ≤ m ∧ k + m = n ∧
      p = Nat.totient k + Nat.totient m / 2 + 1 ∧
      p.Prime ∧ (OMA.S_oeis_a234567.P (p - 1)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a234567_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 14000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a234567_R1_H3_R1_H2_R1_H2_R1
