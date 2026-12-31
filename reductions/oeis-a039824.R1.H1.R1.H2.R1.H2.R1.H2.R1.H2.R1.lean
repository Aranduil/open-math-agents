import OMAReductions.R_oeis_a039824_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a039824_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset Polynomial OMA.S_oeis_a039824

def H1 : Prop :=
  ∀ n k : ℕ, 600 < n → n ≤ 1200 → 65 ≤ n → (n^2+n+9)/3 < k → k+1 < n^2-(n^2-n+4)/2 →
    (P n).coeff k = (P n).coeff (k+1) →
    ∃ t : ℕ, t ≤ n^2-5 ∧ (P n).coeff k < (P n).coeff t

def H2 : Prop :=
  ∀ n k : ℕ, 1200 < n → 65 ≤ n → (n^2+n+9)/3 < k → k+1 < n^2-(n^2-n+4)/2 →
    (P n).coeff k = (P n).coeff (k+1) →
    ∃ t : ℕ, t ≤ n^2-5 ∧ (P n).coeff k < (P n).coeff t

theorem main : H1 → H2 → OMA.R_oeis_a039824_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n k hlo
  by_cases h : n ≤ 1200
  · exact h1 n k hlo h
  · exact h2 n k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a039824_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
