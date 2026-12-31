import OMAReductions.R_oeis_a067126_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (100300, 200600] at k = 150450.
-/

namespace OMA.R_oeis_a067126_R1_H2_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a067126
open OMA.S_oeis_a067126 A067126Deficit
open OMA.S_oeis_a067126 OMA.R_oeis_a067126_R1
open OMA.S_oeis_a067126
open OMA.S_oeis_a067126
open OMA.S_oeis_a067126
open OMA.S_oeis_a067126 A067126Deficit
open OMA.S_oeis_a067126
open OMA.S_oeis_a067126 A067126Deficit
open OMA.S_oeis_a067126 A067126Gap A067126Deficit

def H1 : Prop :=
  ∀ k : ℕ, 100300 < k → k ≤ 150450 → k ≤ 70500000000000 →
    (∃ r : ℕ, r.Prime ∧ k^2 < r ∧ r < k*(k+1)) ∧
    (∃ r : ℕ, r.Prime ∧ k*(k+1) < r ∧ r < (k+1)^2)

def H2 : Prop :=
  ∀ k : ℕ, 150450 < k → k ≤ 200600 → k ≤ 70500000000000 →
    (∃ r : ℕ, r.Prime ∧ k^2 < r ∧ r < k*(k+1)) ∧
    (∃ r : ℕ, r.Prime ∧ k*(k+1) < r ∧ r < (k+1)^2)

theorem main : H1 → H2 → OMA.R_oeis_a067126_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 150450
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a067126_R1_H2_R1_H1_R1_H2_R1_H1_R1
