import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R2

/-!
# Two blocks with four points which meet outside the point `0` of degree five

The five blocks through `0` cover all but at most two points. The three steps are the positions of
the points which are not covered: the common point of the two blocks with four points is one of
them; it is not, and all of them are in a block with four points; it is not, and one of them is in
no block with four points.
-/

open Finset

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R2_H4_R1

/-- The common point of the two blocks with four points is in no block with `0`. -/
def H1 : Prop := ∀ F : Finset (Finset (Fin 13)), (∀ b ∈ F, #b = 3 ∨ #b = 4) →
  (∀ a ∈ F, ∀ b ∈ F, a ≠ b → #(a ∩ b) ≤ 1) → (∀ v : Fin 13, #(F.filter fun b => v ∈ b) ≤ 5) →
  #(F.filter fun b => (0 : Fin 13) ∈ b) = 5 → #(F.filter fun b => #b = 4) = 2 → 9 ≤ #F → #F ≤ 13 →
  (∀ a ∈ F, ∀ b ∈ F, a ≠ b → #a = 4 → #b = 4 → (a ∩ b).Nonempty ∧ 0 ∉ a ∧ 0 ∉ b) →
  (∃ v : Fin 13, (∀ b ∈ F, #b = 4 → v ∈ b) ∧
    ¬ (∃ c ∈ F, (0 : Fin 13) ∈ c ∧ v ∈ c)) →
  (∃ c : Finset (Fin 13) → Fin 6, ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∨
  (∃ (q : Equiv.Perm (Fin 13)) (c : Finset (Fin 13) → Fin 13),
    (∀ b ∈ F, ∀ i ∈ b, ∃ j : Fin 13, q i + q j = c b ∧ ∃ a ∈ F, i ∈ a ∧ j ∈ a) ∧
    ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∨
  ∃ K ⊆ F, #K = 7 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty

/-- The common point is in a block with `0`, and every point which is in no block with `0` is in a
block with four points. -/
def H2 : Prop := ∀ F : Finset (Finset (Fin 13)), (∀ b ∈ F, #b = 3 ∨ #b = 4) →
  (∀ a ∈ F, ∀ b ∈ F, a ≠ b → #(a ∩ b) ≤ 1) → (∀ v : Fin 13, #(F.filter fun b => v ∈ b) ≤ 5) →
  #(F.filter fun b => (0 : Fin 13) ∈ b) = 5 → #(F.filter fun b => #b = 4) = 2 → 9 ≤ #F → #F ≤ 13 →
  (∀ a ∈ F, ∀ b ∈ F, a ≠ b → #a = 4 → #b = 4 → (a ∩ b).Nonempty ∧ 0 ∉ a ∧ 0 ∉ b) →
  (∀ v : Fin 13, (∀ b ∈ F, #b = 4 → v ∈ b) →
    (∃ c ∈ F, (0 : Fin 13) ∈ c ∧ v ∈ c)) →
  (∀ v : Fin 13, (∃ c ∈ F, (0 : Fin 13) ∈ c ∧ v ∈ c) ∨
    (∃ b ∈ F, #b = 4 ∧ v ∈ b)) →
  (∃ c : Finset (Fin 13) → Fin 6, ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∨
  (∃ (q : Equiv.Perm (Fin 13)) (c : Finset (Fin 13) → Fin 13),
    (∀ b ∈ F, ∀ i ∈ b, ∃ j : Fin 13, q i + q j = c b ∧ ∃ a ∈ F, i ∈ a ∧ j ∈ a) ∧
    ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∨
  ∃ K ⊆ F, #K = 7 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty

/-- The common point is in a block with `0`, and some point is in no block with `0` and in no block
with four points. -/
def H3 : Prop := ∀ F : Finset (Finset (Fin 13)), (∀ b ∈ F, #b = 3 ∨ #b = 4) →
  (∀ a ∈ F, ∀ b ∈ F, a ≠ b → #(a ∩ b) ≤ 1) → (∀ v : Fin 13, #(F.filter fun b => v ∈ b) ≤ 5) →
  #(F.filter fun b => (0 : Fin 13) ∈ b) = 5 → #(F.filter fun b => #b = 4) = 2 → 9 ≤ #F → #F ≤ 13 →
  (∀ a ∈ F, ∀ b ∈ F, a ≠ b → #a = 4 → #b = 4 → (a ∩ b).Nonempty ∧ 0 ∉ a ∧ 0 ∉ b) →
  (∀ v : Fin 13, (∀ b ∈ F, #b = 4 → v ∈ b) →
    (∃ c ∈ F, (0 : Fin 13) ∈ c ∧ v ∈ c)) →
  (∃ v : Fin 13, ¬ (∃ c ∈ F, (0 : Fin 13) ∈ c ∧ v ∈ c) ∧
    ¬ (∃ b ∈ F, #b = 4 ∧ v ∈ b)) →
  (∃ c : Finset (Fin 13) → Fin 6, ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∨
  (∃ (q : Equiv.Perm (Fin 13)) (c : Finset (Fin 13) → Fin 13),
    (∀ b ∈ F, ∀ i ∈ b, ∃ j : Fin 13, q i + q j = c b ∧ ∃ a ∈ F, i ∈ a ∧ j ∈ a) ∧
    ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∨
  ∃ K ⊆ F, #K = 7 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R2.H4 := by
  intro h1 h2 h3 F a1 a2 a3 a4 a5 a6 a7 a8
  by_cases hA : ∀ v : Fin 13, (∀ b ∈ F, #b = 4 → v ∈ b) →
      (∃ c ∈ F, (0 : Fin 13) ∈ c ∧ v ∈ c)
  · by_cases hB : ∀ v : Fin 13, (∃ c ∈ F, (0 : Fin 13) ∈ c ∧ v ∈ c) ∨
        (∃ b ∈ F, #b = 4 ∧ v ∈ b)
    · exact h2 F a1 a2 a3 a4 a5 a6 a7 a8 hA hB
    · obtain ⟨v, hv⟩ := not_forall.mp hB
      exact h3 F a1 a2 a3 a4 a5 a6 a7 a8 hA ⟨v, not_or.mp hv⟩
  · obtain ⟨v, hv⟩ := not_forall.mp hA
    exact h1 F a1 a2 a3 a4 a5 a6 a7 a8 ⟨v, Classical.not_imp.mp hv⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R2_H4_R1
