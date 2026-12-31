import OMAReductions.R_oeis_a356756_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at p = 75.
-/

namespace OMA.R_oeis_a356756_R1_H2_R1_H2_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ p k : ℕ, p ≤ 75 → p.Prime → 5 ≤ p → p ≤ k → 1000000 < p*k →
    (p*k)%2 = 1 →
    (p*k)%105 ∈ ({2,4,11,14,16,17,20,23,26,29,31,32,34,37,38,41,44,46,47,52,53,
      56,59,62,65,67,71,74,76,77,80,83,86,89,92,94,95,97,101,104} : Finset ℕ) →
    (∀ W ∈ Icc 1 (p*k), 2*W^2 ≤ (p*k) →
      W ≤ 2*((range W).filter fun x => (x^2+x+(p*k)%W).Coprime W).card) →
    2*((Icc 1 (p*k)).filter fun x => (x^2-x+p*k).Prime).card ≤ p*k

def H2 : Prop :=
  ∀ p k : ℕ, 75 < p → p ≤ 150 → p.Prime → 5 ≤ p → p ≤ k → 1000000 < p*k →
    (p*k)%2 = 1 →
    (p*k)%105 ∈ ({2,4,11,14,16,17,20,23,26,29,31,32,34,37,38,41,44,46,47,52,53,
      56,59,62,65,67,71,74,76,77,80,83,86,89,92,94,95,97,101,104} : Finset ℕ) →
    (∀ W ∈ Icc 1 (p*k), 2*W^2 ≤ (p*k) →
      W ≤ 2*((range W).filter fun x => (x^2+x+(p*k)%W).Coprime W).card) →
    2*((Icc 1 (p*k)).filter fun x => (x^2-x+p*k).Prime).card ≤ p*k

theorem main : H1 → H2 → OMA.R_oeis_a356756_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 p k hhi
  by_cases h : p ≤ 75
  · exact h1 p k h
  · exact h2 p k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a356756_R1_H2_R1_H2_R1_H1_R1_H1_R1
