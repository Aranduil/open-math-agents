import OMAReductions.R_mo_21520_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_mo_21520_R1_H2_R1_H1_R1

open OMA.S_mo_21520
open scoped Classical

def H1 : Prop :=
  ∀ n k r t : ℕ, n ≤ 150 → 3 ≤ r → 1 ≤ t → t < k → k < n → n < t + r * (n - k) →
    ∀ F : Finset (Finset (Fin n)), F.Nonempty → (∀ A ∈ F, A.card = k) → multiInter r t F →
    ∃ i : ℕ, t + r * i ≤ n ∧ F.card ≤ (frankl n k r t i).card

def H2 : Prop :=
  ∀ n k r t : ℕ, 150 < n → n ≤ 300 → 3 ≤ r → 1 ≤ t → t < k → k < n → n < t + r * (n - k) →
    ∀ F : Finset (Finset (Fin n)), F.Nonempty → (∀ A ∈ F, A.card = k) → multiInter r t F →
    ∃ i : ℕ, t + r * i ≤ n ∧ F.card ≤ (frankl n k r t i).card

theorem main : H1 → H2 → OMA.R_mo_21520_R1_H2_R1.H1 := by
  intro h1 h2 n k r t hhi
  by_cases h : n ≤ 150
  · exact h1 n k r t h
  · exact h2 n k r t (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_21520_R1_H2_R1_H1_R1
