import OMAReductions.R_oeis_a301303_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a301303_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a301303

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → ¬ 4 ∣ n →
    n ∉ ([1,2,3,7,115,151,219,267,1151,1367] : List ℕ) →
    (∀ d m : ℕ, 1 < d → n = d^6*m →
      m ∈ ([1,2,3,7,115,151,219,267,1151,1367] : List ℕ)) → 1 < a n

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → ¬ 4 ∣ n →
    n ∉ ([1,2,3,7,115,151,219,267,1151,1367] : List ℕ) →
    (∀ d m : ℕ, 1 < d → n = d^6*m →
      m ∈ ([1,2,3,7,115,151,219,267,1151,1367] : List ℕ)) → 1 < a n

theorem main : H1 → H2 → OMA.R_oeis_a301303_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a301303_R1_H2_R1_H2_R1_H2_R1
