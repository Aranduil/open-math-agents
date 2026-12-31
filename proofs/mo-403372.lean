import OMAStatements.S_mo_403372
import Mathlib

open OMA.S_mo_403372

theorem OMA.cnt403372 (p : ℕ) [NeZero p] (a b : ZMod p) (hab : a ≠ b) :
    (Finset.univ.filter fun u : ZMod p => u ≠ a ∧ u ≠ b).card = p - 2 := by
  have h : (Finset.univ.filter fun u : ZMod p => u ≠ a ∧ u ≠ b) = (Finset.univ.erase a).erase b := by
    ext u
    simp [and_comm]
  rw [h, Finset.card_erase_of_mem (by simp [hab.symm]), Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, ZMod.card]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_403372.main := by
  intro p q _ _ hpq a b c d hab hcd
  unfold survivors
  rw [← OMA.cnt403372 p a b hab, ← OMA.cnt403372 q c d hcd, ← Finset.card_product]
  apply Finset.card_bij (fun x _ => ZMod.chineseRemainder hpq x)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hx ⊢
    tauto
  · intro x _ y _ h
    exact (ZMod.chineseRemainder hpq).injective h
  · intro y hy
    refine ⟨(ZMod.chineseRemainder hpq).symm y, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      RingEquiv.apply_symm_apply] at hy ⊢
    tauto
