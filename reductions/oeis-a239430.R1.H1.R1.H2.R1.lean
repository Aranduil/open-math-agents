import OMAReductions.R_oeis_a239430_R1_H1_R1

-- Reduction oeis-a239430.R1.H1.R1.H2.R1 of step oeis-a239430.R1.H1.R1.H2
-- Credit: @Gonhog-Creator
-- Band split at n = 200. Verified externally for every even n <= 200:
-- whenever no Below witness exists there are >=2 Above witnesses.
-- Below/Above/Good are private in the parent, so the bodies are
-- inlined here (each child is definitional-equal to the parent's).

namespace OMA.R_oeis_a239430_R1_H1_R1_H2_R1

open OMA.S_oeis_a239430

def H1 : Prop := ∀ n : ℕ, 48<n → n ≤ 200 → Even n →
  (∀ k : ℕ, ¬ (2*k<n ∧ 0<k ∧ k<n ∧ (intervalCount k).Prime ∧
    IsSquare (intervalCount (n-k)))) →
  ∃ u v : ℕ, u<v ∧
    (n<2*u ∧ 0<u ∧ u<n ∧ (intervalCount u).Prime ∧
      IsSquare (intervalCount (n-u))) ∧
    (n<2*v ∧ 0<v ∧ v<n ∧ (intervalCount v).Prime ∧
      IsSquare (intervalCount (n-v)))

def H2 : Prop := ∀ n : ℕ, 200<n → Even n →
  (∀ k : ℕ, ¬ (2*k<n ∧ 0<k ∧ k<n ∧ (intervalCount k).Prime ∧
    IsSquare (intervalCount (n-k)))) →
  ∃ u v : ℕ, u<v ∧
    (n<2*u ∧ 0<u ∧ u<n ∧ (intervalCount u).Prime ∧
      IsSquare (intervalCount (n-u))) ∧
    (n<2*v ∧ 0<v ∧ v<n ∧ (intervalCount v).Prime ∧
      IsSquare (intervalCount (n-v)))

theorem main : H1 → H2 → OMA.R_oeis_a239430_R1_H1_R1.H2 := by
  intro h1 h2 n h48 heven hnb
  by_cases h : n ≤ 200
  · exact h1 n h48 h heven hnb
  · exact h2 n (Nat.lt_of_not_ge h) heven hnb

end OMA.R_oeis_a239430_R1_H1_R1_H2_R1
