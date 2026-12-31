import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.Hall.Basic

/-! Add one dummy endpoint for each unit of allowed matching deficiency. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ N n T U hdisjoint
  have hcover (P : Finset V) (hPT : P ⊆ T) :
      5 * (#P + #(U.filter fun y => ∀ x ∈ P, x ∉ N y)) < 2 * n := by
    simpa only [disjoint_left] using hdisjoint P hPT
  let a := (2 * n - 1) / 5
  let q := a - #U
  have hU : #U ≤ a := by
    have h := hcover ∅ (empty_subset T)
    simp only [notMem_empty, false_implies, implies_true, filter_true, card_empty, zero_add] at h
    dsimp [a]
    omega
  let R (x : ↥T) : ↥U ⊕ Fin q → Prop := Sum.elim (fun y => x.1 ∈ N y.1) (fun _ => True)
  have hHall (X : Finset ↥T) : #X ≤ #{p | ∃ x ∈ X, R x p} := by
    by_cases hX : X.Nonempty
    · let P := X.image Subtype.val
      have hPT : P ⊆ T := by
        intro x hx
        obtain ⟨z, _, rfl⟩ := mem_image.mp hx
        exact z.property
      have hcard : #P = #X := card_image_of_injective X Subtype.val_injective
      let hits := U.attach.filter fun y => ∃ x ∈ X, x.1 ∈ N y.1
      have hhit : hits.map (Function.Embedding.subtype _) =
          U.filter fun y => ¬(∀ x ∈ P, x ∉ N y) := by
        ext y
        simp only [mem_map, mem_filter, hits, mem_attach, true_and,
          Function.Embedding.subtype_apply, not_forall, not_not, P, mem_image]
        constructor
        · rintro ⟨z, ⟨x, hx, hn⟩, rfl⟩
          exact ⟨z.property, x.1, ⟨x, hx, rfl⟩, hn⟩
        · rintro ⟨hy, _, ⟨x, hx, rfl⟩, hn⟩
          exact ⟨⟨y, hy⟩, ⟨x, hx, hn⟩, rfl⟩
      have hsplit := card_filter_add_card_filter_not (s := U) (fun y => ∀ x ∈ P, x ∉ N y)
      rw [← hhit, card_map] at hsplit
      have hbound := hcover P hPT
      have hsum : #{p | ∃ x ∈ X, R x p} = #hits + q := by
        have heq : ({p | ∃ x ∈ X, R x p} : Finset (↥U ⊕ Fin q)) =
            hits.disjSum univ := by
          ext p
          cases p
          · simp [R, hits]
          · simpa [R, Finset.Nonempty] using hX
        rw [heq, card_disjSum]
        simp
      rw [hsum]
      dsimp [a, q] at *
      omega
    · simp [not_nonempty_iff_eq_empty.mp hX]
  obtain ⟨f, hinj, hR⟩ :=
    (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp hHall
  refine ⟨⟨f, hinj⟩, ?_⟩
  intro x y h
  change f x = Sum.inl y at h
  have hx := hR x
  rw [h] at hx
  exact hx
