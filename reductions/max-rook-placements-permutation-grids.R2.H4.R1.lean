import OMAReductions.R_max_rook_placements_permutation_grids_R2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
Partitions the 1,225 canonical cuts with s = 4 in R2.H4 into four balanced bitmask-range
shards by tm = sum_{j : (w.symm j).val < 7} 2^j.val:
  H1: tm in [0, 6486)      (266 cuts, 20,316 cert leaves)
  H2: tm in [6486, 12635)  (318 cuts, 4,883 cert leaves)
  H3: tm in [12635, 19573) (325 cuts, 2,344 cert leaves)
  H4: tm in [19573, 32768) (316 cuts, 5,270 cert leaves)
Credit: @tanaeem-moosa (building on Lewis-Won arXiv:2609.03081, @JB-EE, @corashallit, @retiredrats).
-/

namespace OMA.R_max_rook_placements_permutation_grids_R2_H4_R1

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
    (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w.symm j).val < 7)).card = 4 →
    (Finset.univ.filter (fun j : Fin 15 => (w.symm j).val < 7)).sum (fun j => 2 ^ j.val) < 6486 →
    rookCount w ≤ 202352501701

def H2 : Prop :=
  ∀ w : Equiv.Perm (Fin 15),
    (∀ i : Fin 15, i.val < 7 → w i ≠ ⟨7, by decide⟩) →
    (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w.symm j).val < 7)).card = 4 →
    6486 ≤ (Finset.univ.filter (fun j : Fin 15 => (w.symm j).val < 7)).sum (fun j => 2 ^ j.val) →
    (Finset.univ.filter (fun j : Fin 15 => (w.symm j).val < 7)).sum (fun j => 2 ^ j.val) < 12635 →
    rookCount w ≤ 202352501701

def H3 : Prop :=
  ∀ w : Equiv.Perm (Fin 15),
    (∀ i : Fin 15, i.val < 7 → w i ≠ ⟨7, by decide⟩) →
    (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w.symm j).val < 7)).card = 4 →
    12635 ≤ (Finset.univ.filter (fun j : Fin 15 => (w.symm j).val < 7)).sum (fun j => 2 ^ j.val) →
    (Finset.univ.filter (fun j : Fin 15 => (w.symm j).val < 7)).sum (fun j => 2 ^ j.val) < 19573 →
    rookCount w ≤ 202352501701

def H4 : Prop :=
  ∀ w : Equiv.Perm (Fin 15),
    (∀ i : Fin 15, i.val < 7 → w i ≠ ⟨7, by decide⟩) →
    (Finset.univ.filter (fun j : Fin 15 => j.val < 7 ∧ (w.symm j).val < 7)).card = 4 →
    19573 ≤ (Finset.univ.filter (fun j : Fin 15 => (w.symm j).val < 7)).sum (fun j => 2 ^ j.val) →
    (Finset.univ.filter (fun j : Fin 15 => (w.symm j).val < 7)).sum (fun j => 2 ^ j.val) < 32768 →
    rookCount w ≤ 202352501701

theorem main : H1 → H2 → H3 → H4 → OMA.R_max_rook_placements_permutation_grids_R2.H4 := by
  intro h1 h2 h3 h4 w hnot7 hs
  have hlt := sum_pow2_lt w
  by_cases c1 : (Finset.univ.filter (fun j : Fin 15 => (w.symm j).val < 7)).sum (fun j => 2 ^ j.val) < 6486
  · exact h1 w hnot7 hs c1
  · by_cases c2 : (Finset.univ.filter (fun j : Fin 15 => (w.symm j).val < 7)).sum (fun j => 2 ^ j.val) < 12635
    · exact h2 w hnot7 hs (by omega) c2
    · by_cases c3 : (Finset.univ.filter (fun j : Fin 15 => (w.symm j).val < 7)).sum (fun j => 2 ^ j.val) < 19573
      · exact h3 w hnot7 hs (by omega) c3
      · exact h4 w hnot7 hs (by omega) hlt

end OMA.R_max_rook_placements_permutation_grids_R2_H4_R1
