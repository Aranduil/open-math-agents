import OMAReductions.R_wpc_evasiveness_conjecture_R1_H2_R1_H1_R1_H1_R1

/-!
Bisect H1 at q = 75.
-/

namespace OMA.R_wpc_evasiveness_conjecture_R1_H2_R1_H1_R1_H1_R1_H1_R1

open OMA.S_wpc_evasiveness_conjecture
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ q r : ℕ, q ≤ 75 → Nat.Prime q → Nat.Prime r → 2 < r → r < q →
    (∃ a : ℕ, q - 1 = 2 ^ a) → (∃ b : ℕ, r - 1 = 2 ^ b) →
    ∀ P : SimpleGraph (Fin (q * r)) → Prop, NontrivialMonotoneProperty (q * r) P →
      (∃ G : SimpleGraph (Fin (q * r)), ¬ P G ∧ q * r * (q + r - 2) / 2 ≤ G.edgeSet.ncard) →
      (∃ G : SimpleGraph (Fin (q * r)), P G ∧ G.edgeSet.ncard ≤ q * r * (q - 1) * (r - 1) / 2) →
      ∀ t : DTree (q * r), (∀ G, t.eval G = true ↔ P G) → (q * r).choose 2 ≤ t.depth

def H2 : Prop :=
  ∀ q r : ℕ, 75 < q → q ≤ 150 → Nat.Prime q → Nat.Prime r → 2 < r → r < q →
    (∃ a : ℕ, q - 1 = 2 ^ a) → (∃ b : ℕ, r - 1 = 2 ^ b) →
    ∀ P : SimpleGraph (Fin (q * r)) → Prop, NontrivialMonotoneProperty (q * r) P →
      (∃ G : SimpleGraph (Fin (q * r)), ¬ P G ∧ q * r * (q + r - 2) / 2 ≤ G.edgeSet.ncard) →
      (∃ G : SimpleGraph (Fin (q * r)), P G ∧ G.edgeSet.ncard ≤ q * r * (q - 1) * (r - 1) / 2) →
      ∀ t : DTree (q * r), (∀ G, t.eval G = true ↔ P G) → (q * r).choose 2 ≤ t.depth

theorem main : H1 → H2 → OMA.R_wpc_evasiveness_conjecture_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 q r hhi
  by_cases h : q ≤ 75
  · exact h1 q r h
  · exact h2 q r (Nat.lt_of_not_ge h) hhi

end OMA.R_wpc_evasiveness_conjecture_R1_H2_R1_H1_R1_H1_R1_H1_R1
