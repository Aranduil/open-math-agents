import OMAReductions.R_oeis_a350768_R1_H3_R1_H2_R1

/-!
Bisect H1 band (300, 600] at k = 450.
-/

namespace OMA.R_oeis_a350768_R1_H3_R1_H2_R1_H1_R1

open OMA.S_oeis_a350768

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 450 → ∃ C N : ℕ, ∀ t : ℕ, N ≤ t → ∀ s : ℕ, s ≤ t →
    ((terms s).toFinset.filter fun x => (terms s).count x = k).card ≤
      C * ((terms t).toFinset.filter fun x => (terms t).count x = k).card

def H2 : Prop :=
  ∀ k : ℕ, 450 < k → k ≤ 600 → ∃ C N : ℕ, ∀ t : ℕ, N ≤ t → ∀ s : ℕ, s ≤ t →
    ((terms s).toFinset.filter fun x => (terms s).count x = k).card ≤
      C * ((terms t).toFinset.filter fun x => (terms t).count x = k).card

theorem main : H1 → H2 → OMA.R_oeis_a350768_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 450
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a350768_R1_H3_R1_H2_R1_H1_R1
