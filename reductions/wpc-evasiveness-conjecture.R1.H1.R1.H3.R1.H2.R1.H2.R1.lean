import OMAReductions.R_wpc_evasiveness_conjecture_R1_H1_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 1248.
-/

namespace OMA.R_wpc_evasiveness_conjecture_R1_H1_R1_H3_R1_H2_R1_H2_R1

open OMA.S_wpc_evasiveness_conjecture

def H1 : Prop :=
  ∀ n : ℕ, 624 < n → n ≤ 1248 → Even n → ¬ IsPrimePow n →
    ∀ P : SimpleGraph (Fin n) → Prop, NontrivialMonotoneProperty n P →
      ∀ t : DTree n, (∀ G, t.eval G = true ↔ P G) → n.choose 2 ≤ t.depth

def H2 : Prop :=
  ∀ n : ℕ, 1248 < n → Even n → ¬ IsPrimePow n →
    ∀ P : SimpleGraph (Fin n) → Prop, NontrivialMonotoneProperty n P →
      ∀ t : DTree n, (∀ G, t.eval G = true ↔ P G) → n.choose 2 ≤ t.depth

theorem main : H1 → H2 → OMA.R_wpc_evasiveness_conjecture_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1248
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_wpc_evasiveness_conjecture_R1_H1_R1_H3_R1_H2_R1_H2_R1
