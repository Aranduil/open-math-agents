import OMAReductions.R_mo_338748_R1
import Mathlib

-- Credit: @ordinarybob

-- Credit: @bigdegenenergy

namespace OMA.P_mo_338748_R1_H2

open Finset

lemma sum_zmod (p : ℕ) [NeZero p] (f : ℕ → ℤ) :
    ∑ i ∈ range p, f i = ∑ z : ZMod p, f z.val := by
  cases p
  · cases NeZero.ne 0 rfl
  exact (Fin.sum_univ_eq_sum_range f _).symm

lemma sum_Ico (p : ℕ) [NeZero p] (f : ℕ → ℤ) :
    ∑ t ∈ Ico 1 p, f t = ∑ z ∈ univ.erase (0 : ZMod p), f z.val := by
  rw [sum_erase_eq_sub (mem_univ _), ← sum_zmod p f, sum_range_eq_add_Ico f (NeZero.pos p),
    ZMod.val_zero, add_sub_cancel_left]

lemma d_val (p : ℕ) [NeZero p] (x y : ZMod p) :
    (x.val : ℤ) - y.val + (if x.val < y.val then (p : ℤ) else 0) = (x - y).val := by
  have h : x - y = ((x.val - y.val + if x.val < y.val then (p : ℤ) else 0 : ℤ) : ZMod p) := by
    split_ifs <;> simp
  have := x.val_lt
  have := y.val_lt
  rw [h, ZMod.val_intCast, Int.emod_eq_of_lt] <;> split_ifs <;> omega

end OMA.P_mo_338748_R1_H2

open Finset OMA.S_mo_338748 OMA.P_mo_338748_R1_H2 in
theorem OMA.solution : OMA.R_mo_338748_R1.H2 := by
  intro p hp _
  have : Fact p.Prime := ⟨hp⟩
  dsimp only
  rw [sum_Ico p]
  simp [sum_zmod p, inv, d_val, ← ZMod.val_intCast, ZMod.natCast_zmod_val, -ZMod.natCast_val,
    -sum_erase_eq_sub]
  rw [← add_sum_erase univ _ (mem_univ 0), two_mul, add_assoc]
  congr 1
  · rw [← Equiv.sum_comp (Equiv.neg _)]
    simp
  refine Eq.trans (sum_congr rfl fun x hx =>
    Eq.symm ((mulRight_bijective₀ x (ne_of_mem_erase hx)).sum_comp _)) ?_
  rw [sum_comm, ← add_sum_erase univ _ (mem_univ 0)]
  congr 1
  · rw [sum_erase _ (by simp)]
    simp
  refine sum_congr rfl fun t ht => ?_
  have := ne_of_mem_erase ht
  by_cases h : t = 1
  · norm_num [h]
  have := sub_ne_zero.2 (Ne.symm h)
  rw [sum_erase _ (by simp)]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ _ this) _ _ fun x => ?_
  simp
  congr 3
  · ring
  · field_simp
    ring
