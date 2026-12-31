import OMAReductions.R_mo_291268_R2
import Mathlib

/-!
# Simultaneous avoidance with a different direction for each curve
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

Each forbidden set has relative size at most 2/p. The coordinate
chosen for a curve is fixed, but the two exceptional values may
depend on all the other coordinates.
-/
open scoped Classical
open Finset
noncomputable section
namespace FiberCount

variable {p d : ℕ} [NeZero p]

theorem local_bound (f : (Fin d → ZMod p) → Prop) (i : Fin d)
    (h : ∀ b : Fin d → ZMod p, (univ.filter fun x => f (Function.update b i x)).card ≤ 2) :
    (univ.filter f).card * p ≤ 2 * Fintype.card (Fin d → ZMod p) := by
  let B := {j : Fin d // j ≠ i} → ZMod p
  let e : (Fin d → ZMod p) ≃ ZMod p × B := Equiv.piSplitAt i (fun _ => ZMod p)
  let base := fun b : B => e.symm (0,b)
  let vals := fun b : B => univ.filter fun x => f (Function.update (base b) i x)
  let row := fun b : B => (vals b).image (Function.update (base b) i)
  have cover : univ.filter f ⊆ univ.biUnion row := by
    intro a ha
    have re : Function.update (base (e a).2) i (a i) = a := by
      funext j
      by_cases j' : j = i
      · simp [j']
      rw [Function.update_of_ne j']
      exact (Equiv.piSplitAt_symm_apply i (fun _ => ZMod p) (0,(e a).2) j).trans (by rw [dif_neg j'];rfl)
    refine mem_biUnion.mpr ⟨(e a).2,mem_univ _,mem_image.mpr ⟨a i,?_,re⟩⟩
    exact mem_filter.mpr ⟨mem_univ _,by rw [re]; exact (mem_filter.mp ha).2⟩
  have size := card_biUnion_le_card_mul univ row 2 fun b _ => card_image_le.trans (h (base b))
  have eq := Fintype.card_congr e
  rw [Fintype.card_prod,ZMod.card] at eq
  refine (Nat.mul_le_mul_right p ((card_le_card cover).trans size)).trans ?_
  rw [card_univ,eq]
  exact le_of_eq (by ring)

end FiberCount

theorem OMA.solution : OMA.R_mo_291268_R2.H3 := by
  intro p d np hp ι S hs bad h
  let U := (univ : Finset (Fin d → ZMod p))
  let F := fun a => U.filter (bad a)
  have each (a) (ha : a ∈ S) : (F a).card * p ≤ 2*U.card := by
    rcases h a ha with no | ⟨i,bnd⟩
    · have emp : F a = ∅ := filter_eq_empty_iff.mpr fun x _ => no x
      simp [emp]
    · simpa only [F,U,card_univ] using FiberCount.local_bound (bad a) i bnd
  have pos : 0 < U.card := card_pos.mpr ⟨0,mem_univ _⟩
  have size : (S.biUnion F).card * p < U.card * p := calc
    _ ≤ (∑ a ∈ S, (F a).card) * p := Nat.mul_le_mul_right p card_biUnion_le
    _ = ∑ a ∈ S, (F a).card * p := sum_mul _ _ _
    _ ≤ ∑ _a ∈ S, 2 * U.card := sum_le_sum each
    _ = U.card * (2*S.card) := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_left hs pos
  obtain ⟨b,_,avoid⟩ := exists_mem_notMem_of_card_lt_card (lt_of_mul_lt_mul_right size (Nat.zero_le _))
  refine ⟨b,fun a ha hb => avoid (mem_biUnion.mpr ⟨a,ha,?_⟩)⟩
  exact mem_filter.mpr ⟨mem_univ _,hb⟩
