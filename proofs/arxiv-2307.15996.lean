import OMAStatements.S_arxiv_2307_15996
import Mathlib

namespace OMA.P_arxiv_2307_15996

open OMA.S_arxiv_2307_15996

abbrev Cell := Fin 4 × Fin 6

abbrev Board := Finset (Finset Cell)

open Finset

private instance (a b : Cell) : Decidable (gridAdj a b) := by
  unfold gridAdj
  infer_instance

/-- Explicit locked 8-tile 3-omino tiling of the `4 × 6` grid:
```
A C C C G G
A D D F F G
A B D F H H
B B E E E H
```
-/
private def locked : Board :=
  {{(0, 0), (1, 0), (2, 0)},
   {(2, 1), (3, 0), (3, 1)},
   {(0, 1), (0, 2), (0, 3)},
   {(1, 1), (1, 2), (2, 2)},
   {(3, 2), (3, 3), (3, 4)},
   {(1, 3), (1, 4), (2, 3)},
   {(0, 4), (0, 5), (1, 5)},
   {(2, 4), (2, 5), (3, 5)}}

private def bars : Board :=
  {{(0, 0), (0, 1), (0, 2)},
   {(0, 3), (0, 4), (0, 5)},
   {(1, 0), (1, 1), (1, 2)},
   {(1, 3), (1, 4), (1, 5)},
   {(2, 0), (2, 1), (2, 2)},
   {(2, 3), (2, 4), (2, 5)},
   {(3, 0), (3, 1), (3, 2)},
   {(3, 3), (3, 4), (3, 5)}}

-- Quantify over just the listed sets, including for candidate splits.
private abbrev allTiles (T : Board) (P : Finset Cell → Prop) [DecidablePred P] :=
  (T.filter P).card = T.card

private lemma each {T : Board} {P : Finset Cell → Prop} [DecidablePred P]
    (h : allTiles T P) : ∀ x ∈ T, P x := card_filter_eq_iff.mp h

-- A centre joined to both other cells suffices to certify each original tile.
private lemma valid (T : Board)
    (hc : allTiles T fun P => P.card = 3 ∧ ∃ z ∈ P, ∀ x ∈ P, x = z ∨ gridAdj x z)
    (hd : allTiles T fun P => allTiles T fun Q => P ≠ Q → Disjoint P Q)
    (hv : ∀ x : Cell, ∃ P ∈ T, x ∈ P) : IsTiling 3 T := by
  refine ⟨?_,fun P hp => each (each hd P hp),hv⟩
  intro P hP
  obtain ⟨h,z,hz,hc⟩ := each hc P hP
  refine ⟨h,⟨z,hz⟩,?_⟩
  intro x hx y hy
  apply Relation.ReflTransGen.trans (b := z)
  · rcases hc x hx with rfl|e
    · exact .refl
    · exact .single ⟨hx,hz,e⟩
  · rcases hc y hy with rfl|e
    · exact .refl
    · exact .single ⟨hz,hy,by unfold gridAdj at e ⊢;grind⟩

private lemma tiling : IsTiling 3 locked := valid _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- For ruling out a new split we only need the first edge of a path.
private abbrev neighbours (P : Finset Cell) := ∀ x ∈ P, ∃ y ∈ P, gridAdj x y

private lemma necessary {P : Finset Cell} (h : IsPolyomino 3 P) : neighbours P := by
  intro x hx
  obtain ⟨y,hy,hyx⟩ := Finset.exists_mem_ne (show 1 < P.card by rw [h.1];decide) x
  obtain ⟨z,⟨_,hz,e⟩,_⟩ := (h.2.2 x hx y hy).cases_head.resolve_left hyx.symm
  exact ⟨z,hz,e⟩

private lemma check : allTiles locked fun A => allTiles locked fun B => A ≠ B →
    allTiles (powersetCard 3 (A ∪ B)) fun P => neighbours P → neighbours ((A ∪ B) \ P) → P=A ∨ P=B := by
  decide +kernel

private lemma step {T : Board} (h : ReComStep 3 locked T) : T = locked := by
  obtain ⟨A,hA,B,hB,hne,P,Q,hP,hQ,hd,hu,rfl⟩ := h
  have eq : (A ∪ B) \ P = Q := by rw [hu,union_sdiff_cancel_left hd]
  have hp : P ∈ powersetCard 3 (A ∪ B) := mem_powersetCard.mpr
    ⟨by rw [hu];exact subset_union_left,hP.1⟩
  have h₀ := tiling.2.1 A hA B hB hne
  rcases each (each (each check A hA) B hB hne) P hp (necessary hP) (eq.symm ▸ necessary hQ) with rfl|rfl
  · rw [union_sdiff_cancel_left h₀] at eq
    subst Q
    rw [insert_erase (by simp [hB,hne.symm]),insert_erase hA]
  · rw [union_comm,union_sdiff_cancel_left h₀.symm] at eq
    subst Q
    rw [insert_comm,insert_erase (by simp [hB,hne.symm]),insert_erase hA]

private lemma fixed {T : Board} (h : Relation.ReflTransGen (ReComStep 3) locked T) : T = locked := by
  induction h with
  | refl => rfl
  | tail _ e ih => subst ih;exact step e

end OMA.P_arxiv_2307_15996

open OMA.P_arxiv_2307_15996 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2307_15996.main) := by
  intro h
  have hb := valid bars (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (show bars ≠ locked by decide +kernel) (fixed (h 4 6 3 (by decide) (by decide) (by decide)
    locked bars tiling hb))
