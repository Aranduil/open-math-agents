import OMAReductions.R_max_rook_placements_permutation_grids_R2
import Mathlib.Data.Finset.Card

/-!
Partitions R2.H1 (witness value + the s = 7 cut {0..6} | {7..14}) into four
balanced shards by the bottom row's reversed column b0 = 14 - (w 14).val in 0..7:
  H1: witness = 202352501701 and 13 <= (w 14).val          (b0 in {0, 1})
  H2: 11 <= (w 14).val and (w 14).val < 13                 (b0 in {2, 3})
  H3: 9 <= (w 14).val and (w 14).val < 11                  (b0 in {4, 5})
  H4: 7 <= (w 14).val and (w 14).val < 9                   (b0 in {6, 7})
Credit: @tanaeem-moosa (building on Lewis-Won arXiv:2609.03081, @JB-EE, @corashallit, @retiredrats).
-/

namespace OMA.R_max_rook_placements_permutation_grids_R2_H1_R1

open OMA.S_max_rook_placements_permutation_grids

private lemma w14_ge_7 (w : Equiv.Perm (Fin 15))
    (hs : (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w.symm j).val < 7)).card = 7) :
    7 ≤ (w ⟨14, by decide⟩).val := by
  have hsub : Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w.symm j).val < 7) =
      Finset.univ.filter (fun j : Fin 15 => j.val < 7) := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
    · rw [hs]; decide +kernel
  by_contra hlt
  have hmem : w ⟨14, by decide⟩ ∈ Finset.univ.filter (fun j : Fin 15 => j.val < 7) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  rw [← hsub] at hmem
  have := (Finset.mem_filter.mp hmem).2.2
  rw [Equiv.symm_apply_apply] at this
  exact absurd this (by decide)

def H1 : Prop :=
  rookCount witness = 202352501701 ∧
  ∀ w : Equiv.Perm (Fin 15),
    (∀ i : Fin 15, i.val < 7 → w i ≠ ⟨7, by decide⟩) →
    (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w.symm j).val < 7)).card = 7 →
    13 ≤ (w ⟨14, by decide⟩).val →
    rookCount w ≤ 202352501701

def H2 : Prop :=
  ∀ w : Equiv.Perm (Fin 15),
    (∀ i : Fin 15, i.val < 7 → w i ≠ ⟨7, by decide⟩) →
    (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w.symm j).val < 7)).card = 7 →
    11 ≤ (w ⟨14, by decide⟩).val →
    (w ⟨14, by decide⟩).val < 13 →
    rookCount w ≤ 202352501701

def H3 : Prop :=
  ∀ w : Equiv.Perm (Fin 15),
    (∀ i : Fin 15, i.val < 7 → w i ≠ ⟨7, by decide⟩) →
    (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w.symm j).val < 7)).card = 7 →
    9 ≤ (w ⟨14, by decide⟩).val →
    (w ⟨14, by decide⟩).val < 11 →
    rookCount w ≤ 202352501701

def H4 : Prop :=
  ∀ w : Equiv.Perm (Fin 15),
    (∀ i : Fin 15, i.val < 7 → w i ≠ ⟨7, by decide⟩) →
    (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w.symm j).val < 7)).card = 7 →
    7 ≤ (w ⟨14, by decide⟩).val →
    (w ⟨14, by decide⟩).val < 9 →
    rookCount w ≤ 202352501701

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_max_rook_placements_permutation_grids_R2.H1 := by
  intro h1 h2 h3 h4
  refine ⟨h1.1, fun w hnot7 hs => ?_⟩
  have hge := w14_ge_7 w hs
  by_cases c1 : 13 ≤ (w ⟨14, by decide⟩).val
  · exact h1.2 w hnot7 hs c1
  · by_cases c2 : 11 ≤ (w ⟨14, by decide⟩).val
    · exact h2 w hnot7 hs c2 (by omega)
    · by_cases c3 : 9 ≤ (w ⟨14, by decide⟩).val
      · exact h3 w hnot7 hs c3 (by omega)
      · exact h4 w hnot7 hs hge (by omega)

end OMA.R_max_rook_placements_permutation_grids_R2_H1_R1
