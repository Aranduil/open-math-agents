import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.Hall.Basic

/-! A Hall matching loses at most the unused part of the independence bound. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G a hAlpha T U hTU hT hU
  let q := a - #U
  have hUcard : #U ≤ a := by simpa using hAlpha U hU
  let R (x : ↥T) : ↥U ⊕ Fin q → Prop := Sum.elim (fun y => G.Adj x y) (fun _ => True)
  have hHall (X : Finset ↥T) : #X ≤ #{p | ∃ x ∈ X, R x p} := by
    by_cases hX : X.Nonempty
    · let P := X.image Subtype.val
      have hPT : P ⊆ T := by
        intro x hx
        obtain ⟨z, _, rfl⟩ := mem_image.mp hx
        exact z.property
      let missed := U.filter fun y => ∀ x ∈ P, ¬G.Adj x y
      let hits := U.attach.filter fun y : ↥U => ∃ x ∈ X, G.Adj x.1 y.1
      have hIndep : G.IsIndepSet (↑(P ∪ missed) : Set V) := by
        intro x hx y hy hxy hAdj
        rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
        · exact hT (hPT hx) (hPT hy) hxy hAdj
        · exact (mem_filter.mp hy).2 x hx hAdj
        · exact (mem_filter.mp hx).2 y hy hAdj.symm
        · exact hU (mem_filter.mp hx).1 (mem_filter.mp hy).1 hxy hAdj
      have hDisj : Disjoint P missed :=
        hTU.mono hPT (filter_subset _ _)
      have hcard : #P = #X := card_image_of_injective X Subtype.val_injective
      have hBound : #X + #missed ≤ a := by
        simpa only [Set.ncard_coe_finset, card_union_of_disjoint hDisj, hcard]
          using hAlpha _ hIndep
      have hHit : hits.map (Function.Embedding.subtype _) =
          U.filter fun y => ¬(∀ x ∈ P, ¬G.Adj x y) := by
        ext y
        simp only [mem_map, mem_filter, hits, mem_attach, true_and,
          Function.Embedding.subtype_apply, not_forall, not_not, P, mem_image]
        constructor
        · rintro ⟨z, ⟨x, hx, hn⟩, rfl⟩
          exact ⟨z.property, x.1, ⟨x, hx, rfl⟩, hn⟩
        · rintro ⟨hy, _, ⟨x, hx, rfl⟩, hn⟩
          exact ⟨⟨y, hy⟩, ⟨x, hx, hn⟩, rfl⟩
      have hSplit := card_filter_add_card_filter_not (s := U) (fun y => ∀ x ∈ P, ¬G.Adj x y)
      rw [← hHit, card_map] at hSplit
      change #missed + #hits = #U at hSplit
      have hSum : #{p | ∃ x ∈ X, R x p} = #hits + q := by
        have heq : ({p | ∃ x ∈ X, R x p} : Finset (↥U ⊕ Fin q)) =
            hits.disjSum univ := by
          ext p
          cases p
          · simp [R, hits]
          · simpa [R, Finset.Nonempty] using hX
        rw [heq, card_disjSum]
        simp
      rw [hSum]
      dsimp [q]
      omega
    · simp [not_nonempty_iff_eq_empty.mp hX]
  obtain ⟨f, hInjective, hR⟩ :=
    (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp hHall
  let real (x : ↥T) := ∃ y : ↥U, f x = Sum.inl y
  let matched := (univ : Finset ↥T).filter real
  let P := matched.map (Function.Embedding.subtype _)
  have hPT : P ⊆ T := by
    intro x hx
    obtain ⟨z, _, rfl⟩ := mem_map.mp hx
    exact z.property
  have hDummy : #((univ : Finset ↥T).filter fun x => ¬real x) ≤ q := by
    calc
      _ = #(((univ : Finset ↥T).filter fun x => ¬real x).map ⟨f, hInjective⟩) :=
        (card_map _).symm
      _ ≤ #((univ : Finset (Fin q)).map Function.Embedding.inr) := by
        apply card_le_card
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hz
        have hn := (mem_filter.mp hx).2
        cases hfx : f x with
        | inl y => exact (hn ⟨y, hfx⟩).elim
        | inr y => exact mem_map.mpr ⟨y, mem_univ _, hfx.symm⟩
      _ = q := by simp
  have hSplit := card_filter_add_card_filter_not (s := (univ : Finset ↥T)) real
  rw [card_univ, Fintype.card_coe] at hSplit
  have hCard : #P = #matched := card_map _
  refine ⟨P, hPT, ?_, ?_⟩
  · change #matched + #((univ : Finset ↥T).filter fun x => ¬real x) = #T at hSplit
    change #((univ : Finset ↥T).filter fun x => ¬real x) ≤ a - #U at hDummy
    omega
  · let lift (x : ↥P) : ↥T := ⟨x, hPT x.property⟩
    have hReal (x : ↥P) : real (lift x) := by
      obtain ⟨z, hz, heq⟩ := mem_map.mp x.property
      have hz' : z = lift x := Subtype.ext heq
      exact hz' ▸ (mem_filter.mp hz).2
    let g (x : ↥P) : ↥U := (hReal x).choose
    have hg (x : ↥P) : f (lift x) = Sum.inl (g x) := (hReal x).choose_spec
    refine ⟨⟨g, ?_⟩, ?_⟩
    · intro x y hxy
      apply Subtype.ext
      have hLift : lift x = lift y :=
        hInjective ((hg x).trans ((congrArg Sum.inl hxy).trans (hg y).symm))
      exact congrArg (fun z : ↥T => z.1) hLift
    · intro x
      have hx := hR (lift x)
      rw [hg x] at hx
      exact hx
