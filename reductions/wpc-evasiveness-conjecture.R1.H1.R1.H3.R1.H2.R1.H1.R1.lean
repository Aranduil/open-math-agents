import OMAReductions.R_wpc_evasiveness_conjecture_R1_H1_R1_H3_R1_H2_R1

/-!
Bisect H1 band (312, 624] at n = 468.
-/

namespace OMA.R_wpc_evasiveness_conjecture_R1_H1_R1_H3_R1_H2_R1_H1_R1

open OMA.S_wpc_evasiveness_conjecture

def H1 : Prop :=
  ∀ n : ℕ, 312 < n → n ≤ 468 → Even n → ¬ IsPrimePow n →
    ∀ P : SimpleGraph (Fin n) → Prop, NontrivialMonotoneProperty n P →
      ∀ t : DTree n, (∀ G, t.eval G = true ↔ P G) → n.choose 2 ≤ t.depth

def H2 : Prop :=
  ∀ n : ℕ, 468 < n → n ≤ 624 → Even n → ¬ IsPrimePow n →
    ∀ P : SimpleGraph (Fin n) → Prop, NontrivialMonotoneProperty n P →
      ∀ t : DTree n, (∀ G, t.eval G = true ↔ P G) → n.choose 2 ≤ t.depth

theorem main : H1 → H2 → OMA.R_wpc_evasiveness_conjecture_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 468
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_wpc_evasiveness_conjecture_R1_H1_R1_H3_R1_H2_R1_H1_R1
