import OMAReductions.R_oeis_a287299_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 24000.
-/

namespace OMA.R_oeis_a287299_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a287299

def H1 : Prop :=
  ∀ n : ℕ, 12000 < n → n ≤ 24000 → n%4≠1 →
    ∃ p b : ℕ, p.Prime ∧ IsNonprimeSquarefree b ∧ n=p^2+b

def H2 : Prop :=
  ∀ n : ℕ, 24000 < n → n%4≠1 →
    ∃ p b : ℕ, p.Prime ∧ IsNonprimeSquarefree b ∧ n=p^2+b

theorem main : H1 → H2 → OMA.R_oeis_a287299_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 24000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a287299_R1_H2_R1_H1_R1_H2_R1_H2_R1
