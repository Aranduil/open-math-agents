import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R2_H2_R1_H4_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R2_H2_R1_H4_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ m r : ℕ, m ≤ 150 → ∀ (F : Finset (Finset (Fin m))),
  13 ≤ m → 2 * m - 1 ≤ r → 2 * F.card + m ≤ 2 ^ m →
  ∅ ∈ F → Finset.univ ∈ F → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
  (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) → (∃ A ∈ F, A.Nonempty ∧ 2 * A.card < m) →
  (m = 13 → 6 ≤ ((F.filter (fun A => A.card + 7 ≤ m)).biUnion id).card) →
  Function.Injective (fun i : Fin m => F.filter (i ∈ ·)) →
  Function.Injective (fun i : Fin m => (F.filter (i ∉ ·)).biUnion id) →
  F.card = 2 * r + 1 →
  (∀ i : Fin m, (F.filter (i ∈ ·)).card ≤ r) →
  (∀ S ∈ F, S.card = 3 →
    3 ≤ (F.filter (fun B => Disjoint B S ∧ (∃ a ∈ S, insert a B ∈ F) ∧ (∃ c ∈ S, insert c B ∉ F))).card ∧
    (F.filter (fun A => (A ∩ S).card = 2)).card + 3 ≤ (F.filter (fun A => (A ∩ S).card = 1)).card) →
  (∀ S ∈ F, S.card = 4 →
    2 ≤ ((F ×ˢ S).filter (fun p => Disjoint p.1 S ∧ insert p.2 p.1 ∈ F ∧ (∃ c ∈ S, insert c p.1 ∉ F))).card) →
  (∀ S ∈ F, (F.filter (Disjoint · S)).card ≤ (F.filter (S ⊆ ·)).card ∧
    (3 ≤ S.card → S.card ≤ (S.card - 2) * (F.filter (fun X =>
      1 ≤ (X ∩ S).card ∧ 2 * (X ∩ S).card < S.card ∧ (X \ S) ∪ (S \ X) ∉ F)).card)) →
  (∀ i j : Fin m, i ≠ j →
    (F.filter (fun A => i ∈ A ∧ j ∈ A)).card < (F.filter (fun A => i ∉ A ∧ j ∉ A)).card ∧
    ∃ M ∈ F, M = (F.filter (fun A => i ∉ A ∧ j ∉ A)).biUnion id ∧ 3 ≤ M.card) →
  (∀ i : Fin m, ∃ M ∈ F, M = (F.filter (i ∉ ·)).biUnion id ∧
    F.card + 2 * M.card + 2 * M.card.choose 2 < 2 ^ (M.card + 1)) →
  (∀ T ⊆ F, (∀ A ∈ T, A.card = 3) → (T.card = 3 → 6 ≤ (T.biUnion id).card) ∧
    (T.card = 4 → 8 ≤ (T.biUnion id).card) ∧ (T.card = 5 → 9 ≤ (T.biUnion id).card)) →
  (∀ U : Finset (Fin m), U.card = 5 → (∃ i ∈ U, U.erase i ∉ F) ∧
    (∀ S ∈ F, S.card = 3 → S ⊆ U → ∃ a ∈ S, U.erase a ∉ F) ∧
    (∀ A ∈ F, ∀ B ∈ F, A.card = 3 → B.card = 3 → A ≠ B → A ⊆ U → B ⊆ U →
      ∀ x ∈ A ∩ B, U.erase x ∉ F)) →
  2 * (∑ A ∈ F, A.card) < m * F.card →
  (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
  ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

def H2 : Prop :=
  ∀ m r : ℕ, 150 < m → m ≤ 300 → ∀ (F : Finset (Finset (Fin m))),
  13 ≤ m → 2 * m - 1 ≤ r → 2 * F.card + m ≤ 2 ^ m →
  ∅ ∈ F → Finset.univ ∈ F → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
  (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) → (∃ A ∈ F, A.Nonempty ∧ 2 * A.card < m) →
  (m = 13 → 6 ≤ ((F.filter (fun A => A.card + 7 ≤ m)).biUnion id).card) →
  Function.Injective (fun i : Fin m => F.filter (i ∈ ·)) →
  Function.Injective (fun i : Fin m => (F.filter (i ∉ ·)).biUnion id) →
  F.card = 2 * r + 1 →
  (∀ i : Fin m, (F.filter (i ∈ ·)).card ≤ r) →
  (∀ S ∈ F, S.card = 3 →
    3 ≤ (F.filter (fun B => Disjoint B S ∧ (∃ a ∈ S, insert a B ∈ F) ∧ (∃ c ∈ S, insert c B ∉ F))).card ∧
    (F.filter (fun A => (A ∩ S).card = 2)).card + 3 ≤ (F.filter (fun A => (A ∩ S).card = 1)).card) →
  (∀ S ∈ F, S.card = 4 →
    2 ≤ ((F ×ˢ S).filter (fun p => Disjoint p.1 S ∧ insert p.2 p.1 ∈ F ∧ (∃ c ∈ S, insert c p.1 ∉ F))).card) →
  (∀ S ∈ F, (F.filter (Disjoint · S)).card ≤ (F.filter (S ⊆ ·)).card ∧
    (3 ≤ S.card → S.card ≤ (S.card - 2) * (F.filter (fun X =>
      1 ≤ (X ∩ S).card ∧ 2 * (X ∩ S).card < S.card ∧ (X \ S) ∪ (S \ X) ∉ F)).card)) →
  (∀ i j : Fin m, i ≠ j →
    (F.filter (fun A => i ∈ A ∧ j ∈ A)).card < (F.filter (fun A => i ∉ A ∧ j ∉ A)).card ∧
    ∃ M ∈ F, M = (F.filter (fun A => i ∉ A ∧ j ∉ A)).biUnion id ∧ 3 ≤ M.card) →
  (∀ i : Fin m, ∃ M ∈ F, M = (F.filter (i ∉ ·)).biUnion id ∧
    F.card + 2 * M.card + 2 * M.card.choose 2 < 2 ^ (M.card + 1)) →
  (∀ T ⊆ F, (∀ A ∈ T, A.card = 3) → (T.card = 3 → 6 ≤ (T.biUnion id).card) ∧
    (T.card = 4 → 8 ≤ (T.biUnion id).card) ∧ (T.card = 5 → 9 ≤ (T.biUnion id).card)) →
  (∀ U : Finset (Fin m), U.card = 5 → (∃ i ∈ U, U.erase i ∉ F) ∧
    (∀ S ∈ F, S.card = 3 → S ⊆ U → ∃ a ∈ S, U.erase a ∉ F) ∧
    (∀ A ∈ F, ∀ B ∈ F, A.card = 3 → B.card = 3 → A ≠ B → A ⊆ U → B ⊆ U →
      ∀ x ∈ A ∩ B, U.erase x ∉ F)) →
  2 * (∑ A ∈ F, A.card) < m * F.card →
  (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
  ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

theorem main : H1 → H2 → OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R2_H2_R1_H4_R1.H1 := by
  intro h1 h2 m r hhi
  by_cases h : m ≤ 150
  · exact h1 m r h
  · exact h2 m r (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R2_H2_R1_H4_R1_H1_R1
