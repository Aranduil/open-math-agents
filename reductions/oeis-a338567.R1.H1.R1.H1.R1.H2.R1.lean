import OMAReductions.R_oeis_a338567_R1_H1_R1_H1_R1

/-!
Refine H2 at p = 9180687667393523646.
-/

namespace OMA.R_oeis_a338567_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a338567

def H1 : Prop :=
  ∀ p : ℕ, 4590343833696761823 < p → p ≤ 9180687667393523646 → p ≤ 9180687667393523448 → p ≤ 18361375334787046697 → p.Prime →
    (nextPrime p - p) * (nextPrime (nextPrime p) - p) < p

def H2 : Prop :=
  ∀ p : ℕ, 9180687667393523646 < p → p ≤ 9180687667393523448 → p ≤ 18361375334787046697 → p.Prime →
    (nextPrime p - p) * (nextPrime (nextPrime p) - p) < p

theorem main : H1 → H2 → OMA.R_oeis_a338567_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 9180687667393523646
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a338567_R1_H1_R1_H1_R1_H2_R1
