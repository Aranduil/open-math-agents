import OMAReductions.R_UnionClosed_union_closed_R1_H3_R3_H2_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_UnionClosed_union_closed_R1_H3_R3_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (B : Finset (Finset (Fin n))),
    4 ≤ n → ∅ ∈ B → Finset.univ ∈ B →
    UnionClosed.IsUnionClosed B →
    (∀ Y ∈ B, Y.Nonempty → 4 ≤ Y.card) →
    2 * (Finset.univ.image (fun j : Fin n ↦ B.filter (fun Y ↦ j ∈ Y))).card < B.card →
    ∃ j : Fin n, B.card ≤ 2 * (B.filter (fun Y => j ∈ Y)).card

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (B : Finset (Finset (Fin n))),
    4 ≤ n → ∅ ∈ B → Finset.univ ∈ B →
    UnionClosed.IsUnionClosed B →
    (∀ Y ∈ B, Y.Nonempty → 4 ≤ Y.card) →
    2 * (Finset.univ.image (fun j : Fin n ↦ B.filter (fun Y ↦ j ∈ Y))).card < B.card →
    ∃ j : Fin n, B.card ≤ 2 * (B.filter (fun Y => j ∈ Y)).card

theorem main : H1 → H2 → OMA.R_UnionClosed_union_closed_R1_H3_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_UnionClosed_union_closed_R1_H3_R3_H2_R1_H2_R1_H1_R1
