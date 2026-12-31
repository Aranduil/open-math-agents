import OMAReductions.R_max_rook_placements_permutation_grids_R2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
Partitions the 441 canonical cuts with s = 5 in R2.H3 into four balanced bitmask-range
shards by tm = sum_{j : (w.symm j).val < 7} 2^j.val:
  H1: tm in [0, 2336)      (64 cuts, 26,703 cert leaves)
  H2: tm in [2336, 4716)   (96 cuts, 15,970 cert leaves)
  H3: tm in [4716, 12344)  (137 cuts, 4,257 cert leaves)
  H4: tm in [12344, 32768) (144 cuts, 1,756 cert leaves)
Credit: @tanaeem-moosa (building on Lewis-Won arXiv:2609.03081, @JB-EE, @corashallit, @retiredrats).
-/

namespace OMA.R_max_rook_placements_permutation_grids_R2_H3_R1

open OMA.S_max_rook_placements_permutation_grids
open scoped BigOperators

private lemma sum_pow2_lt (w : Equiv.Perm (Fin 15)) :
    (Finset.univ.filter (fun j : Fin 15 => (w.symm j).val < 7)).sum (fun j => 2 ^ j.val) < 32768 := by
  calc (Finset.univ.filter (fun j : Fin 15 => (w.symm j).val < 7)).sum (fun j => 2 ^ j.val)
      ≤ (Finset.univ : Finset (Fin 15)).sum (fun j => 2 ^ j.val) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = 32767 := by decide +kernel
    _ < 32768 := by omega

def H1 : Prop :=
  ∀ w : Equiv.Perm (Fin 15),
    (∀ i : Fin 15, i.val < 7 → w i ≠ ⟨7, by decide⟩) →
    (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w.symm j).val < 7)).card = 5 →
    (Finset.univ.filter (fun j : Fin 15 => (w.symm j).val < 7)).sum (fun j => 2 ^ j.val) < 2336 →
    rookCount w ≤ 202352501701

def H2 : Prop :=
  ∀ w : Equiv.Perm (Fin 15),
    (∀ i : Fin 15, i.val < 7 → w i ≠ ⟨7, by decide⟩) →
    (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w.symm j).val < 7)).card = 5 →
    2336 ≤ (Finset.univ.filter (fun j : Fin 15 => (w.symm j).val < 7)).sum (fun j => 2 ^ j.val) →
    (Finset.univ.filter (fun j : Fin 15 => (w.symm j).val < 7)).sum (fun j => 2 ^ j.val) < 4716 →
    rookCount w ≤ 202352501701

def H3 : Prop :=
  ∀ w : Equiv.Perm (Fin 15),
    (∀ i : Fin 15, i.val < 7 → w i ≠ ⟨7, by decide⟩) →
    (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w.symm j).val < 7)).card = 5 →
    4716 ≤ (Finset.univ.filter (fun j : Fin 15 => (w.symm j).val < 7)).sum (fun j => 2 ^ j.val) →
    (Finset.univ.filter (fun j : Fin 15 => (w.symm j).val < 7)).sum (fun j => 2 ^ j.val) < 12344 →
    rookCount w ≤ 202352501701

def H4 : Prop :=
  ∀ w : Equiv.Perm (Fin 15),
    (∀ i : Fin 15, i.val < 7 → w i ≠ ⟨7, by decide⟩) →
    (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w.symm j).val < 7)).card = 5 →
    12344 ≤ (Finset.univ.filter (fun j : Fin 15 => (w.symm j).val < 7)).sum (fun j => 2 ^ j.val) →
    (Finset.univ.filter (fun j : Fin 15 => (w.symm j).val < 7)).sum (fun j => 2 ^ j.val) < 32768 →
    rookCount w ≤ 202352501701

theorem main : H1 → H2 → H3 → H4 → OMA.R_max_rook_placements_permutation_grids_R2.H3 := by
  intro h1 h2 h3 h4 w hnot7 hs
  have hlt := sum_pow2_lt w
  by_cases c1 : (Finset.univ.filter (fun j : Fin 15 => (w.symm j).val < 7)).sum (fun j => 2 ^ j.val) < 2336
  · exact h1 w hnot7 hs c1
  · by_cases c2 : (Finset.univ.filter (fun j : Fin 15 => (w.symm j).val < 7)).sum (fun j => 2 ^ j.val) < 4716
    · exact h2 w hnot7 hs (by omega) c2
    · by_cases c3 : (Finset.univ.filter (fun j : Fin 15 => (w.symm j).val < 7)).sum (fun j => 2 ^ j.val) < 12344
      · exact h3 w hnot7 hs (by omega) c3
      · exact h4 w hnot7 hs (by omega) hlt

end OMA.R_max_rook_placements_permutation_grids_R2_H3_R1
