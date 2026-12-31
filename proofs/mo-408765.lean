import OMAStatements.S_mo_408765

namespace OMA.S_mo_408765
open Finset

private def rightDepartures {w : ℕ} (p : Tour w) : Finset (Fin (w+1)) :=
  (univ.filter fun i : Fin w => p i.succ < p i.castSucc).image fun i => p i.castSucc

private theorem mem_right {w : ℕ} (p : Tour w) (i : Fin w) :
    p i.castSucc ∈ rightDepartures p ↔ p i.succ < p i.castSucc := by
  simp only [rightDepartures, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · simp
  · exact fun h => ⟨i,h,rfl⟩

private theorem last_not_right {w : ℕ} (p : Tour w) : p (Fin.last w) ∉ rightDepartures p := by
  simp only [rightDepartures, mem_image, not_exists]
  intro i hi
  have hh := congrArg Fin.val (p.injective hi.2)
  grind

private theorem first_iff {w : ℕ} (p : Tour w) (S : Finset (Fin (w+1))) :
    First S p ↔ rightDepartures p ⊆ S := by
  constructor
  · intro h x hx
    rcases mem_image.mp hx with ⟨i,hi,rfl⟩
    aesop
  · exact fun h i hi => h ((mem_right p i).2 hi)

private theorem second_iff {w : ℕ} (p : Tour w) (B : Finset (Fin (w+1))) :
    Second B p ↔ rightDepartures p = B := by
  constructor
  · intro h
    apply le_antisymm ((first_iff p B).1 fun i hi => (h.2 i).1 hi)
    intro x hx
    obtain ⟨j,rfl⟩ := p.surjective x
    refine Fin.lastCases ?_ (fun i hi => (mem_right p i).2 ((h.2 i).2 hi)) j hx
    exact fun hl => (h.1 hl).elim
  · intro h
    exact ⟨h ▸ last_not_right p, fun i => (mem_right p i).symm.trans (by rw [h])⟩

private theorem uniqueIcc {V : Type*} (r B : Finset V) :
    (∃! S : Finset V, S ⊆ B ∧ r ⊆ S) ↔ r = B := by
  constructor
  · rintro ⟨S,⟨hS,hr⟩,hu⟩
    exact (hu r ⟨hr.trans hS, subset_rfl⟩).trans (hu B ⟨subset_rfl,hr.trans hS⟩).symm
  · rintro rfl
    exact ⟨r,⟨subset_rfl,subset_rfl⟩,fun _ h => le_antisymm h.1 h.2⟩

private theorem signed {V : Type*} [DecidableEq V] (r B : Finset V) :
    (∑ S ∈ B.powerset, if r ⊆ S then (-1 : ℤ)^(B.card - S.card) else 0) =
    if r = B then 1 else 0 := by
  classical
  by_cases hr : r ⊆ B
  · rw [← sum_filter]
    have hb : (∑ S ∈ B.powerset.filter (r ⊆ ·), (-1 : ℤ)^(B.card - S.card)) =
        ∑ T ∈ (B \ r).powerset, (-1 : ℤ)^T.card := by
      refine sum_nbij' (B \ ·) (B \ ·) ?_ ?_ ?_ ?_ ?_
      · grind
      · grind
      · grind
      · grind
      · grind
    rw [hb, sum_powerset_neg_one_pow_card]
    simp only [sdiff_eq_empty_iff_subset]
    grind
  · rw [if_neg (fun h => hr h.le)]
    exact sum_eq_zero fun S hS => if_neg fun h => hr (h.trans (mem_powerset.mp hS))

private theorem card_as_sum {V : Type*} [Fintype V] (P : V → Prop) [DecidablePred P] :
    (Nat.card {x : V // P x} : ℤ) = ∑ x : V, if P x then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, sum_boole]

end OMA.S_mo_408765

open OMA.S_mo_408765 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_408765.main := by
  classical
  intro w B
  constructor
  · intro p
    simp only [first_iff, second_iff, uniqueIcc]
  · rw [card_as_sum]
    simp_rw [firstCount, card_as_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    simp only [first_iff, second_iff, mul_ite, mul_zero, mul_one]
    exact (signed (rightDepartures p) B).symm
