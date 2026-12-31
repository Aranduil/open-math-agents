import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R2_H2_R1_H2_R1

/-!
Bisect H1 band (303, 606] at r = 454.
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R2_H2_R1_H2_R1_H1_R1

open Finset
open scoped Pointwise

def H1 : Prop :=
  ∀ r : ℕ, 303 < r → r ≤ 454 → ∀ n k : ℕ, 2 ≤ k → r*k < n →
    (r*k-1).choose r < (n.choose r - (n-k+1).choose r) →
    ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = r) → ¬ H.HasHypergraphMatching k →
    (∀ C : Finset (Fin n), C.card = k-1 → ∃ e ∈ H, Disjoint e C) →
    k * H.card ≤ n.choose r * (k-1) → H.card ≤ (n.choose r - (n-k+1).choose r)

def H2 : Prop :=
  ∀ r : ℕ, 454 < r → r ≤ 606 → ∀ n k : ℕ, 2 ≤ k → r*k < n →
    (r*k-1).choose r < (n.choose r - (n-k+1).choose r) →
    ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = r) → ¬ H.HasHypergraphMatching k →
    (∀ C : Finset (Fin n), C.card = k-1 → ∃ e ∈ H, Disjoint e C) →
    k * H.card ≤ n.choose r * (k-1) → H.card ≤ (n.choose r - (n-k+1).choose r)

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 r hlo hhi
  by_cases h : r ≤ 454
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1020_erdos_1020_R1_H2_R2_H2_R1_H2_R1_H1_R1
