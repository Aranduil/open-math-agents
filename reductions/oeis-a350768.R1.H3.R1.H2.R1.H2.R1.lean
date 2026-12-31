import OMAReductions.R_oeis_a350768_R1_H3_R1_H2_R1

/-!
Refine H2 at k = 1200.
-/

namespace OMA.R_oeis_a350768_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a350768

def H1 : Prop :=
  ∀ k : ℕ, 600 < k → k ≤ 1200 → ∃ C N : ℕ, ∀ t : ℕ, N ≤ t → ∀ s : ℕ, s ≤ t →
    ((terms s).toFinset.filter fun x => (terms s).count x = k).card ≤
      C * ((terms t).toFinset.filter fun x => (terms t).count x = k).card

def H2 : Prop :=
  ∀ k : ℕ, 1200 < k → ∃ C N : ℕ, ∀ t : ℕ, N ≤ t → ∀ s : ℕ, s ≤ t →
    ((terms s).toFinset.filter fun x => (terms s).count x = k).card ≤
      C * ((terms t).toFinset.filter fun x => (terms t).count x = k).card

theorem main : H1 → H2 → OMA.R_oeis_a350768_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1200
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a350768_R1_H3_R1_H2_R1_H2_R1
