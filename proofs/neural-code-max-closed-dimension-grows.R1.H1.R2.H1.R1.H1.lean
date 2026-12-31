import OMAReductions.R_neural_code_max_closed_dimension_grows_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- The single-deletion Bollobás bound was used by @PythonProgrammer77,
-- https://github.com/PythonProgrammer77/open-math-agents/tree/af5f06905374723805e6af2be8052a74084fc1a0/research/closed-dimension-many
-- Here we count every private deletion using Mathlib's Ahlswede-Zhang identity.
-- The complement of a member with t missing letters has mass 1/choose(n,t).
-- Each private deletion contributes t/((t+1) choose(n,t+1)) separately.

open Finset OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R2_H1_R1

namespace DeletionCost

abbrev Word (m : ℕ) := Finset (Fin (m+1))

/-- Each deletion counted here belongs to just one member of F. -/
def priv {m : ℕ} (F : Finset (Word m)) (M : Word m) :=
  M.filter fun i => ∀ N ∈ F, M.erase i ⊆ N → N = M

def marked {m : ℕ} (F : Finset (Word m)) :=
  F.filter fun M => (priv F M).Nonempty


private lemma half_bound (m t : ℕ) :
    (m+1).choose t ≤ 2*m.choose (m/2) := by
  cases t with
  | zero =>
    rw [Nat.choose_zero_right]
    have := Nat.choose_pos (show m/2 ≤ m by omega)
    omega
  | succ k =>
    rw [Nat.choose_succ_succ']
    have := Nat.choose_le_middle k m
    have := Nat.choose_le_middle (k+1) m
    omega

private lemma cost (m t p : ℕ) (ht : 0 < t) (htm : t ≤ m) :
    (2:ℚ) + (if 0 < p then 1 else 0) + p ≤
    4 * (m.choose (m/2):ℚ) * (1 / ((m+1).choose t:ℚ) +
      (p:ℚ) * ((t:ℚ) / (((t:ℚ)+1)*((m+1).choose (t+1):ℚ)))) := by
  set W := (m.choose (m/2):ℚ)
  set A := ((m+1).choose t:ℚ)
  set B := ((m+1).choose (t+1):ℚ)
  set C := (m.choose t:ℚ)
  have a : 0 < A := by unfold A; exact_mod_cast Nat.choose_pos (by omega : t ≤ m+1)
  have b : 0 < B := by unfold B; exact_mod_cast Nat.choose_pos (by omega : t+1 ≤ m+1)
  have c : 0 < C := by unfold C; exact_mod_cast Nat.choose_pos htm
  have ha : A ≤ 2*W := by unfold A W; exact_mod_cast half_bound m t
  have hb : B ≤ 2*W := by unfold B W; exact_mod_cast half_bound m (t+1)
  have hc : C ≤ W := by unfold C W; exact_mod_cast Nat.choose_le_middle t m
  have et : (1:ℚ) ≤ t := by exact_mod_cast ht
  cases p with
  | zero =>
    simp only [lt_self_iff_false, if_false, Nat.cast_zero, zero_mul, add_zero]
    rw [← mul_div_assoc, le_div_iff₀ a]
    linarith
  | succ k =>
    have e : C * ((m:ℚ)+1) = A*((m:ℚ)+1-t) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq m t)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show t ≤ m+1 by omega)] at h
      push_cast at h
      exact h
    have f : ((m:ℚ)+1)*C = B*((t:ℚ)+1) := by
      unfold B C
      exact_mod_cast Nat.add_one_mul_choose_eq m t
    have total : 1 / A + t / (((t:ℚ)+1)*B) = 1 / C := by
      have key : ((t:ℚ)+1)*B = C*(m+1) := by linarith
      rw [key]
      field_simp
      linarith
    have first : 4 ≤ 4 * W * (1 / A + t / (((t:ℚ)+1)*B)) := by
      rw [total, ← mul_div_assoc, le_div_iff₀ c]
      linarith
    have more : 1 ≤ 4 * W * (t / (((t:ℚ)+1)*B)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith
    rw [if_pos (Nat.succ_pos k), Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left more (Nat.cast_nonneg (α:=ℚ) k)]

variable {m : ℕ} (F : Finset (Word m))

private def faces (M : Word m) := insert M ((priv F M).image M.erase)

private lemma owner (ac : IsAntichain (· ⊆ ·) (F : Set (Word m)))
    {M S : Word m} (hm : M ∈ F) (hs : S ∈ faces F M) :
    S ⊆ M ∧ ∀ N ∈ F, S ⊆ N → N = M := by
  rcases mem_insert.mp hs with eq|e
  · subst S
    refine ⟨Subset.rfl,fun N hn sub => ?_⟩
    by_contra h
    exact ac hm hn (Ne.symm h) sub
  obtain ⟨i,hi,rfl⟩ := mem_image.mp e
  exact ⟨erase_subset _ _,(mem_filter.mp hi).2⟩

private def dual := F.image (fun M => Mᶜ)

private noncomputable def fee (S : Word m) : ℚ :=
  ((truncatedInf (dual F) Sᶜ).card:ℚ) /
  (((Sᶜ).card:ℚ) * ((m+1).choose (Sᶜ).card:ℚ))

private lemma fee_eq (ac : IsAntichain (· ⊆ ·) (F : Set (Word m)))
    {M S : Word m} (hm : M ∈ F) (hs : S ∈ faces F M) :
    fee F S = ((Mᶜ).card:ℚ) / (((Sᶜ).card:ℚ) * ((m+1).choose (Sᶜ).card:ℚ)) := by
  obtain ⟨sm,uniq⟩ := owner F ac hm hs
  have ok : Mᶜ ∈ dual F := mem_image_of_mem _ hm
  have inc : Mᶜ ≤ Sᶜ := compl_subset_compl.mpr sm
  have hit : Sᶜ ∈ upperClosure (dual F : Set (Word m)) := ⟨Mᶜ,ok,inc⟩
  have one : {N ∈ dual F | N ≤ Sᶜ} = {Mᶜ} := by
    ext N
    rw [mem_filter,mem_singleton]
    refine ⟨?_,by rintro rfl; exact ⟨ok,inc⟩⟩
    rintro ⟨hin,hle⟩
    obtain ⟨L,hl,rfl⟩ := mem_image.mp hin
    rw [uniq L hl (compl_subset_compl.mp hle)]
  unfold fee
  have eq : truncatedInf (dual F) Sᶜ = Mᶜ := by
    rw [truncatedInf_of_mem hit]
    simp only [one, inf'_singleton, id_eq]
  rw [eq]

private lemma local_bill (ac : IsAntichain (· ⊆ ·) (F : Set (Word m)))
    (proper : ∀ M ∈ F, M ≠ ∅ ∧ M ≠ univ) (M : Word m) (hm : M ∈ F) :
    (2:ℚ) + (if (priv F M).Nonempty then 1 else 0) + (priv F M).card ≤
      4 * (m.choose (m/2):ℚ) * ∑ S ∈ faces F M, fee F S := by
  have t : 0 < (Mᶜ).card := card_pos.mpr
    (nonempty_iff_ne_empty.mpr (by simpa using (proper M hm).2))
  have small : (Mᶜ).card ≤ m := by
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr (proper M hm).1)
    rw [card_compl,Fintype.card_fin]
    omega
  have fresh : M ∉ (priv F M).image M.erase := by
    intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    have hx := (mem_filter.mp hi).1
    exact (notMem_erase i M) (he.symm ▸ hx)
  have inj : Set.InjOn M.erase (priv F M : Set (Fin (m+1))) :=
    (erase_injOn M).mono (show (priv F M : Set (Fin (m+1))) ⊆ M from fun _ h => (mem_filter.mp h).1)
  have fee0 := fee_eq F ac hm (show M ∈ faces F M from mem_insert_self _ _)
  have fees : ∑ i ∈ priv F M, fee F (M.erase i) =
      ((priv F M).card:ℚ) *
      (((Mᶜ).card:ℚ) / ((((Mᶜ).card:ℚ)+1)*((m+1).choose ((Mᶜ).card+1):ℚ))) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun i hi => ?_
    have hs : M.erase i ∈ faces F M := mem_insert_of_mem (mem_image_of_mem _ hi)
    have ne : i ∉ Mᶜ := by simpa using (mem_filter.mp hi).1
    rw [fee_eq F ac hm hs, compl_erase, card_insert_of_notMem ne, Nat.cast_add, Nat.cast_one]
  have pos : ((Mᶜ).card:ℚ) ≠ 0 := by exact_mod_cast t.ne'
  rw [faces,sum_insert fresh,sum_image inj,fees,fee0, ← div_div, div_self pos]
  simpa only [card_pos] using cost m (Mᶜ).card (priv F M).card t small

end DeletionCost

open DeletionCost AhlswedeZhang

theorem OMA.solution : OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R2_H1_R1.H1 := by
  intro m F _priv _B ac many
  have proper : ∀ M ∈ F, M ≠ ∅ ∧ M ≠ univ := by
    intro M hm
    have pair : ∃ N ∈ F, N ≠ M := by
      by_contra! h
      have sub : F ⊆ {M} := fun N hn => mem_singleton.mpr (h N hn)
      have := card_le_card sub
      rw [card_singleton] at this
      omega
    obtain ⟨N,hn,ne⟩ := pair
    constructor
    · rintro rfl
      exact ac hm hn (Ne.symm ne) (empty_subset _)
    · rintro rfl
      exact ac hn hm ne (subset_univ _)
  have non : (dual F).Nonempty :=
    (card_pos.mp (by omega : 0 < F.card)).image _
  have no : ∅ ∉ dual F := by
    intro he
    obtain ⟨M,hm,h⟩ := mem_image.mp he
    exact (proper M hm).2 (by simpa using h)
  have dis : (F : Set (Word m)).PairwiseDisjoint (faces F) := by
    intro M hm N hn ne
    apply disjoint_left.mpr
    intro S hM hN
    exact ne ((owner F ac hn hN).2 M hm (owner F ac hm hM).1)
  have total : (∑ M ∈ F, ∑ S ∈ faces F M, fee F S) ≤ 1 := by
    rw [← sum_biUnion dis]
    refine (sum_le_univ_sum_of_nonneg fun S => ?_).trans_eq ?_
    · unfold fee
      positivity
    let h := infSum_eq_one non no
    unfold infSum at h
    rw [Fintype.card_fin] at h
    rw [← h]
    let flip : Word m ≃ Word m := ⟨compl,compl,compl_compl,compl_compl⟩
    exact Fintype.sum_equiv flip _ _ (fun S => rfl)
  have c := sum_le_sum (local_bill F ac proper)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul] at c
  have e := c.trans (mul_le_mul_of_nonneg_left total (by positivity))
  rw [mul_one,mul_comm (F.card:ℚ)] at e
  change 2*F.card + (marked F).card + (∑ M ∈ F, (priv F M).card) ≤ 4*m.choose (m/2)
  unfold marked
  exact_mod_cast e
