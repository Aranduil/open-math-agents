import OMAReductions.R_mo_153208_R1_H2_R2_H2_R1_H2_R1

/-!
Refine H2 at n = 1220.
-/

namespace OMA.R_mo_153208_R1_H2_R2_H2_R1_H2_R1_H2_R1

open OMA.S_mo_153208

def H1 : Prop :=
  ∀ n : ℕ, 610 < n → n ≤ 1220 → ∀ G H : SimpleGraph (Fin n),
    G.edgeSet.ncard = H.edgeSet.ncard → 4 ≤ G.edgeSet.ncard →
    G.edgeSet.ncard ≤ Gᶜ.edgeSet.ncard →
    (∀ probe : SimpleGraph (Fin n), probe.edgeSet.ncard < G.edgeSet.ncard →
      (Sub probe G ↔ Sub probe H) ∧ (Sub probe Gᶜ ↔ Sub probe Hᶜ)) → Nonempty (G ≃g H)

def H2 : Prop :=
  ∀ n : ℕ, 1220 < n → ∀ G H : SimpleGraph (Fin n),
    G.edgeSet.ncard = H.edgeSet.ncard → 4 ≤ G.edgeSet.ncard →
    G.edgeSet.ncard ≤ Gᶜ.edgeSet.ncard →
    (∀ probe : SimpleGraph (Fin n), probe.edgeSet.ncard < G.edgeSet.ncard →
      (Sub probe G ↔ Sub probe H) ∧ (Sub probe Gᶜ ↔ Sub probe Hᶜ)) → Nonempty (G ≃g H)

theorem main : H1 → H2 → OMA.R_mo_153208_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1220
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_153208_R1_H2_R2_H2_R1_H2_R1_H2_R1
