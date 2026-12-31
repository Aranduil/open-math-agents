import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @TurtlesMaster1

-- Credit: @bigdegenenergy

namespace OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H2

private lemma perm_pow_apply {α : Type*} (g : Equiv.Perm α) (k : ℕ) (x : α) :
    (g ^ k) x = g^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih]

private lemma word_exists {n : ℕ} (a b : Equiv.Perm (Fin n)) (word : List Bool) :
    ∃ w ∈ Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin n))),
      ∀ x : Fin n, w x = word.foldr (fun bit acc => if bit then b acc else a acc) x := by
  induction word with
  | nil =>
    exact ⟨1, Subgroup.one_mem _, fun _ => rfl⟩
  | cons hd tl ih =>
    obtain ⟨w, hw, hwx⟩ := ih
    cases hd with
    | false =>
      refine ⟨a * w, Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) hw, ?_⟩
      intro x
      simp only [Equiv.Perm.mul_apply, List.foldr, Bool.false_eq_true, ↓reduceIte, hwx]
    | true =>
      refine ⟨b * w, Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) hw, ?_⟩
      intro x
      simp only [Equiv.Perm.mul_apply, List.foldr, ↓reduceIte, hwx]

end OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro n a b word
  obtain ⟨w, hw, hwx⟩ := OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H2.word_exists a b word
  refine ⟨w, hw, ?_⟩
  intro k x
  rw [OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H2.perm_pow_apply]
  have hf : (⇑w) = (fun y => word.foldr (fun bit acc => if bit then b acc else a acc) y) := by
    funext y
    exact hwx y
  rw [hf]
